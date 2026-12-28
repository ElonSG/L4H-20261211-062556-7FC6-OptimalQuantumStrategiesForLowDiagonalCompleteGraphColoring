import Square
-- Each colour has its own pair of spectral bases.
noncomputable section
namespace LW.Finite
open Matrix LowWeight
variable {a b n : ℕ} {r h N : ℝ}

lemma invc {A : Mat a a} {B : Mat b b} (ha : Uni A) (hb : Uni B)
    (X : Mat a b) : Aᴴ*(A*X*Bᴴ)*B=X := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha.1,Matrix.one_mul,Matrix.mul_assoc,
    hb.1,Matrix.mul_one]

lemma pull_herm {A Z : Mat a a} (ha : Uni A)
    (he : (Aᴴ*Z*A)ᴴ=Aᴴ*Z*A) : Zᴴ=Z := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc] at he
  have c := congrArg (fun W : Mat a a => A*W*Aᴴ) he
  have v := invc (adjUni ha) (adjUni ha) Zᴴ
  have w := invc (adjUni ha) (adjUni ha) Z
  simp only [conjTranspose_conjTranspose] at v w
  exact v.symm.trans (c.trans w)

lemma pull_half {A : Mat a a} {B : Mat b b} (ha : Uni A) (hb : Uni B)
    {S C : Mat a b} {L Z : Mat a a} {M U : Mat b b} {e : ℝ}
    (f : Half (Aᴴ*S*B) (Aᴴ*C*B) (Aᴴ*L*A) (Aᴴ*Z*A) (Bᴴ*M*B) (Bᴴ*U*B) r e) :
    Half S C L Z M U r e := by
  have au : aux (Bᴴ*U*B) (Bᴴ*M*B) r = Bᴴ*aux U M r*B := by
    rw [aux,aux,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]
  refine ⟨⟨pull_herm ha f.pos.1,?_⟩,pull_herm ha f.herm,?_,?_,?_,?_,?_,?_⟩
  · intro X
    have t := f.pos.2 (Aᴴ*X*B)
    rwa [← conj_mul ha,preserve ha hb] at t
  · intro X
    have t := f.bound (Aᴴ*X*B)
    rwa [← conj_mul ha,preserveQ ha hb,preserveQ ha hb] at t
  · have t := f.small
    rwa [← conj_mul ha,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,
      ← Matrix.mul_sub,preserveQ ha hb] at t
  · have t := f.orth
    rwa [← conj_mul ha,preserve ha hb] at t
  · apply pull_herm hb
    rw [← au]
    exact f.auxh
  · intro X
    have t := f.auxb (Aᴴ*X*B)
    rwa [au,← conj_mul hb,preserveQ ha hb,preserveQ ha hb] at t
  have t := f.pair
  rwa [au,← conj_mul ha,← conj_mul hb,preserveQ ha hb] at t

lemma large_spec (h : ℝ) (x : Fin a → ℝ) :
    large h x = h • (LW.diag x-small x) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp [large,small,diagAt,hi,Complex.real_smul]
  simp [large,small,LW.diag,hij]

lemma mean_formula (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b)
    (r : ℝ) (u v : Mask a b)
    (hu : ∀ i j, 2*(x i*(u i j)^2+y j*(v i j)^2)=harm (x i) (y j)) :
    mean x y S r = 2*q (square x y S) -
      (2*r*mass (LW.diag x) (LW.diag y) (mask S u) (mask S v) -
        ip S (LW.diag x*S*LW.diag y)) := by
  rw [mean,square,mask_q,mass,mask_left,mask_right,mask_ip,mask_ip,mulL,mask_right,mask_ip_one]
  simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [cost,gain,← hu]
  ring

lemma harm_bound (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) (S : Mat a b)
    (A : Mat a a) (B : Mat b b) (ha : Uni A) (hb : Uni B)
    (x : Fin a → ℝ) (y : Fin b → ℝ)
    (ex : Aᴴ*(∑ i, P i)*A = LW.diag x) (ey : Bᴴ*(∑ i, R i)*B = LW.diag y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (rp : 0 ≤ r) :
    let W := Aᴴ*S*B
    mean x y W r ≤ 2*q (square x y W) - (2*r*same P R S-total P R S) := by
  intro W
  choose u v hs hu using fun i j => LowWeight.split (x i) (y j) (hx i) (hy j)
  let D := mask W u
  let F := mask W v
  have eq : D+F=W := by
    ext i j
    simp only [D,F,Matrix.add_apply,mask,← add_mul,← Complex.ofReal_add,hs,Complex.ofReal_one,one_mul]
  let V := A*D*Bᴴ
  let T := A*F*Bᴴ
  have et : V+T=S := by
    rw [show V+T=A*(D+F)*Bᴴ by rw [Matrix.mul_add,Matrix.add_mul],eq]
    unfold W
    simpa only [conjTranspose_conjTranspose] using invc (adjUni ha) (adjUni hb) S
  have l := link S V T et P R hp hr
  have i : same P R S ≤ mass (∑ j,P j) (∑ j,R j) V T :=
    le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => nn _)) l
  have ev : Aᴴ*V*B=D := invc ha hb D
  have ef : Aᴴ*T*B=F := invc ha hb F
  have m : mass (LW.diag x) (LW.diag y) D F = mass (∑ j,P j) (∑ j,R j) V T := by
    rw [← ex,← ey,← ev,← ef,mass,← conj_mul ha,← conj_mul hb,preserve ha hb,preserve ha hb]
    rfl
  have t : ip W (LW.diag x*W*LW.diag y) = total P R S := by
    unfold W
    rw [← ex,← ey,← conj_mul ha,← conj_mul hb,preserve ha hb,sum_both P R hp hr]
  rw [mean_formula x y W r u v hu,t,m]
  linarith only [mul_le_mul_of_nonneg_left i (show 0 ≤ 2*r by positivity)]

end LW.Finite

end

noncomputable section
namespace LW.Finite
open Matrix
variable {a b n : ℕ} {r h : ℝ}

def loss (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (S C : Mat a b) (r : ℝ) := 2*q C - (2*r*same P R S-total P R S)

structure Piece (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (S C : Mat a b) (L Z : Mat a a) (M U : Mat b b) (r h : ℝ) : Prop where
  eqz : Z=h • ((∑ i, P i)-L)
  equ : U=h • ((∑ i, R i)-M)
  f : Half S C L Z M U r (loss P R S C r)
  g : Half Sᴴ Cᴴ M U L Z r (loss P R S C r)
  norm : ip C S = q C
  cross : ip (Z*S) (S*U) ≤ 2*h^2*loss P R S C r
  pos : 0 ≤ loss P R S C r
  off : total P R (S-C) ≤ 2*loss P R S C r

lemma piece (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) (S : Mat a b) (d : Data r h n) :
    ∃ C L Z M U, Piece P R S C L Z M U r h := by
  obtain ⟨A,x,ha,ex,hx⟩ := proj_basis P hp
  obtain ⟨B,y,hb,ey,hy⟩ := proj_basis R hr
  let W := Aᴴ*S*B
  let C := A*square x y W*Bᴴ
  let L := A*small x*Aᴴ
  let M := B*small y*Bᴴ
  let Z := h • ((∑ i, P i)-L)
  let U := h • ((∑ i, R i)-M)
  have c : Aᴴ*C*B=square x y W := invc ha hb _
  have l : Aᴴ*L*A=small x := invc ha ha _
  have m : Bᴴ*M*B=small y := invc hb hb _
  have z : Aᴴ*Z*A=large h x := by
    rw [large_spec,← ex,← l]; simp only [Z,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]
  have u : Bᴴ*U*B=large h y := by
    rw [large_spec,← ey,← m]; simp only [U,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]
  have bnd : mean x y W r ≤ loss P R S C r := by
    rw [loss,← preserveQ ha hb C,c]
    exact harm_bound P R hp hr S A B ha hb x y ex ey (fun i => (hx i).1) (fun j => (hy j).1)
      (by linarith [d.rl])
  obtain ⟨ep,ei,ec,eo⟩ := diagonal_info x y W d hx hy
  refine ⟨C,L,Z,M,U,rfl,rfl,?_,?_,?_,?_,ep.trans bnd,?_⟩
  · apply pull_half ha hb
    rw [c,l,z,m,u]
    exact diag_half x y W d hx hy _ bnd
  · apply pull_half hb ha
    have a1 : Bᴴ*Sᴴ*A=Wᴴ := by
      rw [show W=Aᴴ*S*B from rfl,conjTranspose_mul,conjTranspose_mul,
        conjTranspose_conjTranspose,Matrix.mul_assoc]
    have a2 : Bᴴ*Cᴴ*A=square y x Wᴴ := by
      rw [← square_adj,← c]
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [a1,a2,l,z,m,u]
    exact diag_half y x Wᴴ d hy hx _ (by rw [mean_adj]; exact bnd)
  · rw [← preserve ha hb C S,← preserveQ ha hb C,c]
    exact ei
  · rw [← preserve ha hb (Z*S) (S*U),conj_mul ha,conj_mul hb (U:=A) S U,z,u]
    exact ec.trans (mul_le_mul_of_nonneg_left bnd (by positivity))
  rw [sum_both P R hp hr,← preserve ha hb,
    conj_mul hb (U:=A) ((∑ i,P i)*(S-C)) (∑ i,R i),
    conj_mul ha (U:=A) (∑ i,P i) (S-C),ex,ey,Matrix.mul_sub,Matrix.sub_mul,c]
  exact eo.trans (mul_le_mul_of_nonneg_left bnd (by norm_num))

lemma centers (P : Fam n a) (hp : Complete P) (L Z : Fin 3 → Mat a a)
    (d : Data r h n) (hz : ∀ i, Z i=h • ((∑ j, P i j)-L i)) :
    (∑ i, Z i)=1-h • center L r := by
  have t : (∑ i, ∑ j, P i j) = (n:ℝ) • (1 : Mat a a) := by
    rw [Finset.sum_comm]
    simp only [hp.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  simp only [hz,← Finset.smul_sum,Finset.sum_sub_distrib,t,center,smul_sub,smul_smul]
  have z : h*(n:ℝ)=1+h*r := by linarith only [d.id]
  rw [z,add_smul,one_smul]
  abel

end LW.Finite

end
