import Mathlib
-- Hilbert-Schmidt coordinates and the square estimate from the 7FC7 proof.

noncomputable section
namespace LW
open Matrix
variable {a b c : ℕ}
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℂ
def Pr (A : Mat a a) := Aᴴ = A ∧ A * A = A
def ip (X Y : Mat a b) : ℝ := (Xᴴ * Y).trace.re
def q (X : Mat a b) : ℝ := ip X X

lemma ip_formula (X Y : Mat a b) :
    ip X Y = ∑ i, ∑ j, (star (X i j) * Y i j).re := by
  rw [Finset.sum_comm]
  simp [ip, trace, mul_apply, Complex.re_sum]

lemma formula (X : Mat a b) : q X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [q,ip_formula]
  simp [Complex.normSq_apply]

lemma nn (X : Mat a b) : 0 ≤ q X := by
  rw [formula]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma qadj (X : Mat a b) : q Xᴴ = q X := by
  rw [q, ip,conjTranspose_conjTranspose, trace_mul_comm]; rfl

lemma flip (X Y : Mat a b) : ip X Y = ip Y X := by
  unfold ip
  have h := trace_conjTranspose (Xᴴ * Y)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  rw [h]; simp

lemma plus (X Y Z : Mat a b) : ip X (Y+Z) = ip X Y + ip X Z := by
  simp [ip,Matrix.mul_add]
lemma minus (X Y Z : Mat a b) : ip X (Y-Z) = ip X Y - ip X Z := by
  simp [ip,Matrix.mul_sub]
lemma sc (X Y : Mat a b) (t : ℝ) : ip X (t • Y) = t * ip X Y := by
  simp [ip, Matrix.mul_smul,trace_smul,Complex.real_smul]
lemma plusL (X Y Z : Mat a b) : ip (X+Y) Z = ip X Z + ip Y Z := by
  rw [flip,plus,flip Z X,flip Z Y]
lemma minusL (X Y Z : Mat a b) : ip (X-Y) Z = ip X Z - ip Y Z := by
  rw [flip,minus,flip Z X,flip Z Y]
lemma scL (X Y : Mat a b) (t : ℝ) : ip (t • X) Y = t * ip X Y := by
  rw [flip,sc,flip]
lemma ips {ι : Type} [Fintype ι] (X : Mat a b) (Y : ι → Mat a b) :
    ip X (∑ i, Y i) = ∑ i, ip X (Y i) := by
  simp only [ip,Matrix.mul_sum,trace_sum,Complex.re_sum]

lemma left {A : Mat a a} (ha : Aᴴ = A) (X Y : Mat a b) : ip (A*X) Y = ip X (A*Y) := by
  simp only [ip,conjTranspose_mul,ha,Matrix.mul_assoc]
lemma right {B : Mat b b} (hb : Bᴴ = B) (X Y : Mat a b) : ip (X*B) Y = ip X (Y*B) := by
  unfold ip
  rw [conjTranspose_mul,hb,Matrix.mul_assoc,trace_mul_comm B,Matrix.mul_assoc]

lemma qL {A : Mat a a} (ha : Pr A) (X : Mat a b) : q (A*X) = ip X (A*X) := by
  rw [q,left ha.1,← Matrix.mul_assoc,ha.2]
lemma qR {B : Mat b b} (hb : Pr B) (X : Mat a b) : q (X*B) = ip X (X*B) := by
  rw [q,right hb.1,Matrix.mul_assoc,hb.2]
lemma qLR {A : Mat a a} {B : Mat b b} (ha : Pr A) (hb : Pr B) (X : Mat a b) :
    q (A*X*B) = ip X (A*X*B) := by
  rw [qR hb,left ha.1,← Matrix.mul_assoc A,← Matrix.mul_assoc A,ha.2]

lemma qadd (X Y : Mat a b) : q (X+Y) = q X + q Y + 2*ip X Y := by
  rw [q,plusL,plus,plus,flip Y X,q,q]; ring
lemma qsub (X Y : Mat a b) : q (X-Y) = q X + q Y - 2*ip X Y := by
  rw [q,minusL,minus,minus,flip Y X,q,q]; ring
lemma qscale (t : ℝ) (X : Mat a b) : q (t • X) = t^2*q X := by
  rw [q,scL,sc,q]; ring
lemma qsub_le (X Y : Mat a b) : q (X-Y) ≤ 2*(q X+q Y) := by
  linarith [qsub X Y,qadd X Y,nn (X+Y)]
lemma qtriple (X Y Z : Mat a b) : q (X+Y+Z) ≤ 3*(q X+q Y+q Z) := by
  rw [qadd,qadd,plusL]
  linarith [qsub X Y,nn (X-Y),qsub X Z,nn (X-Z),qsub Y Z,nn (Y-Z)]

/-- The square-completion argument used in DF5C, in rectangular coordinates. -/
lemma split_gap {A : Mat a a} {B : Mat b b} (ha : Pr A) (hb : Pr B) (U V : Mat a b) :
    q (A*U-V*B) + q (A*(U+V)*B) ≤ 2*(q (A*U)+q (V*B)) := by
  let W := A*(U+V)*B
  have aw : A*W = W := by unfold W; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha.2]
  have wb : W*B = W := by unfold W; rw [Matrix.mul_assoc,hb.2]
  have h := nn (A*U+V*B-W)
  rw [qsub,plusL,left ha.1,right hb.1,aw,wb,← plusL, qadd] at h
  have e : q W = ip (U+V) W := qLR ha hb _
  change q (A*U-V*B)+q W ≤ _
  rw [qsub]; linarith

end LW

end

open Matrix
open scoped ComplexOrder
noncomputable section
namespace LW
variable {a b c n : ℕ}
def Uni (U : Mat a a) := Uᴴ * U = 1 ∧ U * Uᴴ = 1

def diag (x : Fin a → ℝ) : Mat a a := diagonal fun i => (x i : ℂ)

lemma diagAt (x : Fin a → ℝ) (i : Fin a) : diag x i i = (x i : ℂ) :=
  diagonal_apply_eq _ _

lemma spectral (X : Mat a a) (hx : Xᴴ = X) :
    ∃ (U : Mat a a) (x : Fin a → ℝ), Uni U ∧ Uᴴ * X * U = diag x := by
  have h : X.IsHermitian := hx
  let U : Mat a a := h.eigenvectorUnitary
  have hu : Uni U := h.eigenvectorUnitary.property
  have eq : X = U * diag h.eigenvalues * Uᴴ := h.spectral_theorem
  refine ⟨U,h.eigenvalues,hu,?_⟩
  calc
    _ = Uᴴ * (U * diag h.eigenvalues * Uᴴ) * U :=
      congrArg (fun W => Uᴴ * W * U) eq
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu.1,one_mul,
      Matrix.mul_assoc,hu.1,mul_one]

lemma adjUni {U : Mat a a} (h : Uni U) : Uni Uᴴ := by
  unfold Uni; rw [conjTranspose_conjTranspose]; exact ⟨h.2,h.1⟩

lemma preserveL {U : Mat a a} (h : Uni U) (X Y : Mat a b) :
    ip (U*X) (U*Y) = ip X Y := by
  unfold ip
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h.1,Matrix.one_mul]
lemma preserveR {V : Mat b b} (h : Uni V) (X Y : Mat a b) :
    ip (X*V) (Y*V) = ip X Y := by
  unfold ip
  rw [conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm Vᴴ,Matrix.mul_assoc,
    Matrix.mul_assoc Y,h.2,Matrix.mul_one]

lemma preserve {U : Mat a a} {V : Mat b b} (h : Uni U) (j : Uni V)
    (X Y : Mat a b) : ip (Uᴴ*X*V) (Uᴴ*Y*V) = ip X Y := by
  rw [preserveR j,preserveL (adjUni h)]

lemma preserveQ {U : Mat a a} {V : Mat b b} (h : Uni U) (j : Uni V)
    (X : Mat a b) : q (Uᴴ*X*V) = q X := preserve h j X X

lemma conj_mul {U : Mat a a} {V : Mat b b} {W : Mat c c} (h : Uni V)
    (X : Mat a b) (Y : Mat b c) :
    Uᴴ*(X*Y)*W = (Uᴴ*X*V)*(Vᴴ*Y*W) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V,h.2,Matrix.one_mul]

lemma conj_pr {U A : Mat a a} (h : Uni U) (ha : Pr A) : Pr (Uᴴ*A*U) := by
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha.1,mul_assoc]
  rw [← conj_mul h,ha.2]

lemma pr_diag {A : Mat a a} (ha : Pr A) (i : Fin a) :
    0 ≤ (A i i).re ∧ (A i i).re ≤ 1 := by
  have pos (B : Mat a a) (hb : Pr B) : 0 ≤ (B i i).re := by
    have p := Matrix.posSemidef_conjTranspose_mul_self B
    rw [hb.1,hb.2] at p
    exact (Complex.nonneg_iff.mp (p.diag_nonneg (i:=i))).1
  refine ⟨pos A ha,?_⟩
  have h := pos (1-A) ⟨by simp [ha.1],by simp [sub_mul,mul_sub,ha.2]⟩
  simpa [sub_nonneg] using h

lemma proj_basis (P : Fin n → Mat a a) (hp : ∀ i, Pr (P i)) :
    ∃ (U : Mat a a) (x : Fin a → ℝ), Uni U ∧ Uᴴ * (∑ i, P i) * U = diag x ∧
      ∀ j, x j ∈ Set.Icc (0:ℝ) (n:ℝ) := by
  obtain ⟨U,x,h,e⟩ := spectral (∑ i, P i) (by
    rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ => (hp i).1)
  refine ⟨U,x,h,e,?_⟩
  intro j
  have v := congrArg (fun X : Mat a a => (X j j).re) e
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Complex.re_sum,
    diagAt,Complex.ofReal_re] at v
  rw [← v]
  refine ⟨Finset.sum_nonneg (fun i _ => (pr_diag (conj_pr h (hp i)) j).1),?_⟩
  have le := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (pr_diag (conj_pr h (hp i)) j).2
  simpa using le
end LW

end

open Matrix
noncomputable section
namespace LW
variable {a b c : ℕ}

lemma qentry (X : Mat a b) (i : Fin a) (j : Fin b) :
    Complex.normSq (X i j) ≤ q X := by
  rw [formula]
  apply le_trans _ (Finset.single_le_sum (f:=fun k => ∑ l, Complex.normSq (X k l))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ i))
  exact Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)

lemma sum_left {n : ℕ} (P : Fin n → Mat a a) (h : ∀ i, Pr (P i)) (S : Mat a b) :
    (∑ i, q (P i*S)) = ip S ((∑ i, P i)*S) := by
  rw [Matrix.sum_mul,ips]
  exact Finset.sum_congr rfl fun i _ => qL (h i) S

lemma sum_right {n : ℕ} (P : Fin n → Mat b b) (h : ∀ i, Pr (P i)) (S : Mat a b) :
    (∑ i, q (S*P i)) = ip S (S*(∑ i, P i)) := by
  rw [Matrix.mul_sum,ips]
  exact Finset.sum_congr rfl fun i _ => qR (h i) S

def total {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b) (S : Mat a b) :=
    ∑ i, ∑ j, q (P i*S*R j)

def same {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b) (S : Mat a b) :=
    ∑ i, q (P i*S*R i)

lemma sum_both {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (h : ∀ i, Pr (P i)) (g : ∀ i, Pr (R i)) (S : Mat a b) :
    total P R S = ip S ((∑ i, P i)*S*(∑ i, R i)) := by
  unfold total
  rw [Matrix.sum_mul, Matrix.sum_mul, ips]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, ips]
  apply Finset.sum_congr rfl
  intro j _
  exact qLR (h i) (g j) S
lemma link (S U V : Mat a b) (hs : U+V=S)
    {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) :
    (∑ i, q (P i*U - V*R i)) + same P R S ≤
    2*(ip U ((∑ i, P i)*U) + ip V (V*(∑ i, R i))) := by
  rw [← sum_left P hp,← sum_right R hr,← hs]
  unfold same
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => split_gap (hp i) (hr i) U V

abbrev Fam (n a : ℕ) := Fin 3 → Fin n → Mat a a
def Complete (P : Fam n a) := (∀ k i, Pr (P k i)) ∧ (∀ i, ∑ k, P k i = 1)

def score (P : Fam n a) (R : Fam n b) (S : Mat a b) (r : ℝ) :=
  ∑ k, (2*r*same (P k) (R k) S - total (P k) (R k) S)


lemma pr_transpose {d : ℕ} {M : Mat d d} (h : Pr M) : Pr Mᵀ := by
  constructor
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, h.1]
  · rw [← transpose_mul, h.2]
end LW
