import Coordinates
-- Convert the original Born probabilities to a three-colour matrix score.

noncomputable section
open Matrix

namespace LW

variable {d e m : ℕ}

def pvmAgreement (S : Mat d e) (P : Fin m → Mat d d) (R : Fin m → Mat e e) : ℝ :=
  (∑ a : Fin m, ∑ i : Fin d × Fin e, ∑ j : Fin d × Fin e,
    star (S i.1 i.2) * P a i.1 j.1 * R a i.2 j.2 * S j.1 j.2).re

lemma pvmAgreement_eq (S : Mat d e) (P : Fin m → Mat d d) (R : Fin m → Mat e e)
    (hP : ∀ a, Pr (P a)) (hR : ∀ a, Pr (R a)) :
    pvmAgreement S P R = ∑ a, q (P a * S * (R a)ᵀ) := by
  have prRight (a : Fin m) : Pr (R a)ᵀ := by
    constructor
    · rw [conjTranspose_transpose_eq_transpose_conjTranspose, (hR a).1]
    · rw [← transpose_mul, (hR a).2]
  simp only [pvmAgreement, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [qLR (hP a) (prRight a), ip_formula]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  ring

def pvmScore {n : ℕ} (S : Mat d e)
    (P : Fin n → Fin 3 → Mat d d) (R : Fin n → Fin 3 → Mat e e) (r : ℝ) : ℝ :=
  2 * r * (∑ x, pvmAgreement S (P x) (R x)) -
    ∑ x, ∑ y, pvmAgreement S (P x) (R y)

lemma pvmScore_eq {n : ℕ} (S : Mat d e)
    (P : Fin n → Fin 3 → Mat d d) (R : Fin n → Fin 3 → Mat e e)
    (hP : ∀ x a, Pr (P x a)) (hR : ∀ y a, Pr (R y a)) (r : ℝ) :
    score (fun k x => P x k) (fun k y => (R y k)ᵀ) S r = pvmScore S P R r := by
  simp only [pvmScore, pvmAgreement_eq S _ _ (hP _) (hR _)]
  unfold score same total
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm (f := fun k x =>
    q (P x k * S * (R x k)ᵀ)), Finset.sum_comm (f := fun k x => ∑ y, q (P x k * S * (R y k)ᵀ))]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

structure Play (n : ℕ) where
  a : ℕ
  b : ℕ
  S : Mat a b
  P : Fin n → Fin 3 → Mat a a
  R : Fin n → Fin 3 → Mat b b
  ha : 0 < a
  hb : 0 < b
  hS : q S = 1
  hP : ∀ x, (∀ k, Pr (P x k)) ∧ (∀ k l, k ≠ l → P x k * P x l = 0) ∧ ∑ k, P x k = 1
  hR : ∀ x, (∀ k, Pr (R x k)) ∧ (∀ k l, k ≠ l → R x k * R x l = 0) ∧ ∑ k, R x k = 1

def Play.gain {n : ℕ} (g : Play n) (r : ℝ) := pvmScore g.S g.P g.R r
variable {n : ℕ}
def pvmWin (ψ : Fin d × Fin e → ℂ) (P : Fin n → Fin 3 → Mat d d)
    (R : Fin n → Fin 3 → Mat e e) (p : ℝ) : ℝ :=
  let c := fun x y => pvmAgreement (Matrix.of fun i j => ψ (i,j)) (P x) (R y)
  ∑ x : Fin n, ∑ y : Fin n,
    if x = y then p / (n : ℝ) * c x y
    else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1)) * (1 - c x y)

private lemma sum_diagonal [AddCommMonoid α] (F : Fin n → Fin n → α) :
    (∑ x, ∑ y, if x = y then F x y else 0) = ∑ x, F x x := by
  simp
private lemma win_by_pairs (n : ℕ) (p r : ℝ) (c : Fin n → Fin n → ℝ)
    (hn : 2 ≤ n) (hr : p / (n : ℝ) + (1 - p) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) * (2 * r)) :
    (∑ x, ∑ y, (if x = y then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (if x = y then c x y else 1 - c x y)) =
      1 - p + ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 * r * (∑ x, c x x) - ∑ x, ∑ y, c x y) := by
  let b : ℝ := (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
  have entry (x y : Fin n) :
      (if x = y then p / (n : ℝ) else b) * (if x = y then c x y else 1 - c x y) =
      b * (1 - c x y) + (if x = y then b * (2 * r * c x y - 1) else 0) := by
    by_cases h : x = y
    · simp only [h, ite_true]
      change p / (n : ℝ) + b = b * (2 * r) at hr
      have t := congrArg (fun z : ℝ => z * c y y) hr
      linarith only [t]
    · simp [h]
  change (∑ x, ∑ y, (if x = y then p / (n : ℝ) else b) *
      (if x = y then c x y else 1 - c x y)) = _
  simp only [entry, Finset.sum_add_distrib, sum_diagonal, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change b * _ + b * _ = 1 - p + b * _
  have hb : b * ((n : ℝ) * ((n : ℝ) - 1)) = 1 - p := by
    dsimp [b]
    exact div_mul_cancel₀ _ (mul_ne_zero hn0 hn1)
  linear_combination hb

theorem pvmWin_score (ψ : Fin d × Fin e → ℂ) (P : Fin n → Fin 3 → Mat d d)
    (R : Fin n → Fin 3 → Mat e e) (p r : ℝ) (hn : 2 ≤ n)
    (hr : p / (n : ℝ) + (1 - p) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) * (2 * r)) :
    let c := fun x y => pvmAgreement (Matrix.of fun i j => ψ (i,j)) (P x) (R y)
    pvmWin ψ P R p = 1 - p + ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 * r * (∑ x, c x x) - ∑ x, ∑ y, c x y) := by
  intro c
  rw [← win_by_pairs n p r c hn hr]
  unfold pvmWin
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y <;> simp [h, c]

def diagonalBias (n : ℕ) (r : ℝ) := (2*r-1) / ((n:ℝ)+2*r-2)

lemma diagonalBias_range (hn : 32 ≤ n) (r : ℝ) (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    0 < diagonalBias n r ∧ diagonalBias n r < 1 ∧
    diagonalBias n r < (2*(n:ℝ)-3)/((3+2)*(n:ℝ)-2*3) := by
  have hn' : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  have den : (0:ℝ) < (n:ℝ)+2*r-2 := by linarith
  have p : diagonalBias n r < 1/3 := by
    unfold diagonalBias
    rw [div_lt_iff₀ den]
    linarith
  exact ⟨div_pos (by linarith) den,by linarith,p.trans (by rw [lt_div_iff₀ (by linarith)]; linarith)⟩

def coeff (n : ℕ) (r : ℝ) := (1 - diagonalBias n r) / ((n:ℝ)*((n:ℝ)-1))

def Play.prob (g : Play n) (r : ℝ) :=
  pvmWin (fun i => g.S i.1 i.2) g.P g.R (diagonalBias n r)

lemma coeff_pos (hn : 32 ≤ n) (r : ℝ) (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    0 < coeff n r := by
  have hn' : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  exact div_pos (sub_pos.mpr (diagonalBias_range hn r h1 h2).2.1)
    (mul_pos (by linarith) (by linarith))

lemma prob_gain (g : Play n) (hn : 32 ≤ n) (r : ℝ) (h1 : 1 ≤ r) :
    g.prob r = 1 - diagonalBias n r + coeff n r * g.gain r := by
  have hn' : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  have den : (0:ℝ) < (n:ℝ)+2*r-2 := by linarith
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have eq : diagonalBias n r / (n:ℝ) + coeff n r = coeff n r * (2*r) := by
    unfold coeff diagonalBias
    field_simp
    ring
  exact pvmWin_score _ _ _ _ _ (by omega) eq

end LW
