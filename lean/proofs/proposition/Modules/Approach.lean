import Game
import Frame
noncomputable section
namespace LW.Ladder
open Matrix
variable {n d : ℕ}

-- Use a different default colour on each side.
private lemma pr_compl {X : Mat d d} (h : Pr X) : Pr (1-X) := by
  refine ⟨by simp [h.1], ?_⟩
  simp [Matrix.sub_mul, Matrix.mul_sub, h.2]

private lemma pvm_pair (X : Mat d d) (hx : Pr X) :
    let A : Fin 3 → Mat d d := ![X, 1-X, 0]
    let B : Fin 3 → Mat d d := ![X, 0, 1-X]
    ((∀ a, Pr (A a)) ∧ (∀ a b, a ≠ b → A a * A b = 0) ∧ ∑ a, A a = 1) ∧
    ((∀ a, Pr ((B a)ᵀ)) ∧ (∀ a b, a ≠ b → (B a)ᵀ * (B b)ᵀ = 0) ∧
      ∑ a, (B a)ᵀ = 1) := by
  intro A B
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro a
    fin_cases a
    · exact hx
    · exact pr_compl hx
    · simp [A, Pr]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [A, Matrix.mul_sub, Matrix.sub_mul, hx.2]
  · simp [A, Fin.sum_univ_three]
  · intro a
    fin_cases a
    · exact pr_transpose hx
    · simp [B, Pr]
    · exact pr_transpose (pr_compl hx)
  · intro a b hab
    have h := (pr_transpose hx).2
    fin_cases a <;> fin_cases b <;> simp_all [B, Matrix.mul_sub, Matrix.sub_mul]
  · simp [B, Fin.sum_univ_three]

private lemma common_color_score {F G : Fam n d} {X : Fin n → Mat d d}
    (S : Mat d d) (r : ℝ) (hF : F 0 = X) (hG : G 0 = X) (hf : F 2 = 0) (hg : G 1 = 0) :
    score F G S r = 2*r*same X X S - total X X S := by
  rw [score, Fin.sum_univ_three, hF, hG, hf, hg]
  have eq0 : q (0 : Mat d d) = 0 := by simp [q, ip]
  simp only [same, total, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, eq0, Finset.sum_const_zero]
  ring


theorem realize (hd : 0 < d) (W : Mat d d) (P : Fin n → Mat d d)
    (hw : Pr W) (ht : 0 < W.trace.re) (hp : ∀ i, Pr (P i))
    (ha : ∀ i, P i * W = P i ∧ W * P i = P i) (c : ℝ)
    (hs : ∑ i, P i = c • W) :
    ∃ g : Play n, ∀ r : ℝ, g.gain r = r^2 - (r-c)^2 := by
  let S := (√(W.trace.re))⁻¹ • W
  have norm : q S = 1 := by
    dsimp only [S]
    rw [qscale,q,ip,hw.1,hw.2,inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne']
  have act (i : Fin n) : P i * S * P i = P i * S := by
    simp only [S,Matrix.mul_smul,Matrix.smul_mul,(ha i).1,(hp i).2]
  have left : (∑ i, P i) * S = c • S := by
    rw [hs]
    dsimp only [S]; rw [Matrix.smul_mul,Matrix.mul_smul,hw.2]
  have right : S * (∑ i, P i) = c • S := by
    rw [hs]
    dsimp only [S]; rw [Matrix.mul_smul,Matrix.smul_mul,hw.2]
  have hsame : same P P S = c := by
    unfold same
    simp only [act]
    rw [sum_left P hp,left,sc]
    change c*q S = c
    rw [norm,mul_one]
  have hall : total P P S = c^2 := by
    rw [sum_both P P hp hp,left,Matrix.smul_mul,right,sc,sc]
    change c*(c*q S) = c^2
    rw [norm]; ring
  let A : Fin n → Fin 3 → Mat d d := fun x => ![P x,1-P x,0]
  let B : Fin n → Fin 3 → Mat d d := fun y a => (![P y,0,1-P y] a)ᵀ
  have hA (x : Fin n) := (pvm_pair _ (hp x)).1
  have hB (y : Fin n) := (pvm_pair _ (hp y)).2
  refine ⟨⟨d,d,S,A,B,hd,hd,norm,hA,hB⟩,fun r => ?_⟩
  change pvmScore S A B r = _
  rw [← pvmScore_eq _ _ _ (fun x a => (hA x).1 a) (fun y a => (hB y).1 a)]
  let F : Fam n d := fun a x => A x a
  let G : Fam n d := fun a y => (B y a)ᵀ
  have f0 : F 0 = P := rfl
  have g0 : G 0 = P := by funext y; exact transpose_transpose (P y)
  have f2 : F 2 = 0 := rfl
  have g1 : G 1 = 0 := by funext y; simp [G, B]
  change score F G S r = _
  rw [common_color_score _ _ f0 g0 f2 g1, hsame, hall]
  ring

theorem fixed {p : ℕ} (hn : 6 ≤ n) (hd : 0 < d) (hp : p ≤ d) :
    let t := 3+(p:ℝ)/d
    ∃ g : Play n, ∀ r : ℝ, g.gain r = r^2 - (r-t/(t-1))^2 := by
  intro t
  obtain ⟨U,hU,hS⟩ := six hd hp
  have ht : 1 < t := by dsimp [t]; linarith [show 0 ≤ (p:ℝ)/d by positivity]
  obtain ⟨W,A,hw,tr,hA,a,s⟩ := naimark U hU t ht hS
  have tr' : 0 < W.trace.re := by rw [tr]; exact mul_pos (sub_pos.mpr ht) (by positivity)
  let b := n-6
  have e : n = 6+b := by dsimp [b]; omega
  let P : Fin (6+b) → Mat (6*d) (6*d) :=
    fun i => (finSumFinEquiv.symm i).elim A (fun _ => 0)
  rw [e]
  refine realize (by omega) W P hw tr' ?_ ?_ _ ?_
  · intro i; unfold P
    cases finSumFinEquiv.symm i
    · exact hA _
    · simp [Pr]
  · intro i; unfold P
    cases finSumFinEquiv.symm i
    · exact a _
    · simp
  · rw [← finSumFinEquiv.sum_comp P, Fintype.sum_sum_type]
    simpa only [P,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const_zero,add_zero] using s

end LW.Ladder

end

noncomputable section
open Matrix
namespace LW.Ladder
variable {n : ℕ}

lemma near (hn : 6 ≤ n) (r : ℝ) (hl : 4/3 ≤ r) (hu : r ≤ 3/2)
    (ε : ℝ) (he : 0 < ε) :
    ∃ g : Play n, r^2-ε < g.gain r := by
  let t := r/(r-1)
  have h : 0 < r-1 := by linarith
  have h3 : 3 ≤ t := by dsimp [t]; rw [le_div_iff₀ h]; linarith
  have h4 : t ≤ 4 := by dsimp [t]; rw [div_le_iff₀ h]; linarith
  have id : r*t-r=t := by dsimp [t]; field_simp; ring
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hdR : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hdn : 0 < d := by exact_mod_cast hdR
  let p := ⌊(t-3)*(d:ℝ)⌋₊
  have hp : (p:ℝ) ≤ (t-3)*(d:ℝ) := Nat.floor_le (mul_nonneg (by linarith) hdR.le)
  have hpd : p ≤ d := by
    have h' : (p:ℝ) ≤ d := by nlinarith
    exact_mod_cast h'
  let v := 3+(p:ℝ)/d
  have hv : 3 ≤ v := by dsimp [v]; linarith [show 0 ≤ (p:ℝ)/d by positivity]
  have hv' : v ≤ t := by
    dsimp [v]; rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hdR]; exact hp
  have hdiff : t-v < 1/(d:ℝ) := by
    have hf : (t-3)*(d:ℝ) < p+1 := Nat.lt_floor_add_one _
    dsimp [v]; field_simp; linarith
  have hsmall : t-v < ε := hdiff.trans ((div_lt_iff₀ hdR).mpr (by
    have h' := (div_lt_iff₀ he).mp hd; linarith))
  have den : 0 < v-1 := by linarith
  have hrel : v/(v-1)-r = (r-1)*(t-v)/(v-1) := by
    field_simp; linarith
  have pos : 0 ≤ v/(v-1)-r := by
    rw [hrel]; exact div_nonneg (mul_nonneg h.le (sub_nonneg.mpr hv')) den.le
  have up : v/(v-1)-r ≤ t-v := by
    rw [hrel,div_le_iff₀ den]
    nlinarith [mul_nonneg (show 0 ≤ v-r by linarith) (sub_nonneg.mpr hv')]
  obtain ⟨g,hg⟩ := fixed hn hdn hpd
  refine ⟨g,?_⟩
  rw [hg,sub_lt_sub_iff_left]
  change (r-v/(v-1))^2 < ε
  nlinarith [mul_nonneg pos (show 0 ≤ 1-(v/(v-1)-r) by linarith)]

end LW.Ladder
