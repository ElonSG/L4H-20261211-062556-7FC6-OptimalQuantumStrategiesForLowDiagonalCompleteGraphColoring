import Coordinates
-- The colour sums need not commute. The cubic estimate controls their excess.
noncomputable section
namespace LW.Finite
open Matrix
variable {a b : ℕ}

lemma ip_adj (X Y : Mat a b) : ip Xᴴ Yᴴ = ip X Y := by
  rw [flip X Y, ip, ip,conjTranspose_conjTranspose,trace_mul_comm]

lemma ip_sum (X : Fin 3 → Mat a b) (Y : Mat a b) :
    ip (∑ i,X i) Y = ∑ i, ip (X i) Y := by
  simp only [flip _ Y,ips]

lemma young (X Y : Mat a b) : ip X Y ≤ q X + q Y := by
  linarith only [nn X,nn Y,nn (X-Y), qsub X Y]

lemma sum3 (X : Fin 3 → Mat a b) :
    q (∑ i, X i) ≤ 3 * ∑ i, q (X i) := by
  simpa only [Fin.sum_univ_three,add_assoc] using qtriple (X 0) (X 1) (X 2)

def Positive (Z : Mat a a) (b : ℕ) : Prop :=
  Zᴴ=Z ∧ ∀ X : Mat a b, 0 ≤ ip X (Z*X)

/-- A cubic bound using the sum of effects, without commutation. -/
lemma cubic (Z : Fin 3 → Mat a a) (A : Mat a a) (h : ℝ)
    (hz : ∀ i, Positive (Z i) b)
    (hs : ∑ i, Z i = 1-h • A) (S : Mat a b) (i : Fin 3) :
    q (Z i*S) ≤ ip S (Z i*S) - h*ip (Z i*S) (A*(Z i*S)) := by
  let X := Z i*S
  have w := (hz i).2 (S-X)
  rw [Matrix.mul_sub,minusL,minus,minus,← left (hz i).1 S X] at w
  have u : ip X (Z i*X) ≤ ∑ j, ip X (Z j*X) :=
    Finset.single_le_sum (fun j _ => (hz j).2 X) (Finset.mem_univ i)
  rw [← ips X (fun j => Z j*X), ← Matrix.sum_mul,hs, Matrix.sub_mul,
    Matrix.one_mul,Matrix.smul_mul,minus,sc] at u
  change 0 ≤ ip S X - ip X X - (ip X X - ip X (Z i*X)) at w
  change ip X X ≤ ip S X - h*ip X (A*X)
  linarith only [w,u]

lemma transfer (Z A : Mat a a) (J : Mat b b) (S : Mat a b) (R : ℝ)
    (hA : Aᴴ=A) (hj : Jᴴ=J)
    (oa : ∀ X : Mat a b, q (A*X) ≤ 10000*q X)
    (oj : ∀ X : Mat a b, q (X*J) ≤ 1024*q X)
    (hR : 0 ≤ R) (ha : q (A*S) ≤ 10^7*R)
    (hu : q (Z*S*J) ≤ 64*R)
    (hv : q (S-Z*S-S*J) ≤ 10000*R) :
    ip (A*(Z*S)) (S-Z*S) ≤ 10^11*R := by
  let v := S-Z*S-S*J
  have eq : A*(Z*S) = A*S-A*S*J-A*v := by
    unfold v; rw [Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc A S J]; abel
  have hq : q (A*(Z*S)) ≤ 5*10^10*R := by
    rw [eq]
    change q v ≤ _ at hv
    linarith only [qsub_le (A*S-A*S*J) (A*v),qsub_le (A*S) (A*S*J),
      oa v,oj (A*S),ha,hv,hR]
  have e : ip (A*(Z*S)) (S*J) = ip (A*S) (Z*S*J) := by
    rw [left hA,← Matrix.mul_assoc A S J,← right hj,flip (Z*S*J)]
  rw [show S-Z*S=v+S*J by unfold v; abel,plus,e]
  change q v ≤ _ at hv
  linarith only [young (A*(Z*S)) v, young (A*S) (Z*S*J), hq,hv,ha,hu,hR]

end LW.Finite

end

noncomputable section
namespace LW.Finite
open Matrix
variable {a b : ℕ}

def center (L : Fin 3 → Mat a a) (r : ℝ) := (∑ i, L i) - r • (1 : Mat a a)
lemma center_h (L : Fin 3 → Mat a a) (r : ℝ) (hl : ∀ i, (L i)ᴴ=L i) :
    (center L r)ᴴ = center L r := by
  simp only [center,conjTranspose_sub,conjTranspose_sum,hl,conjTranspose_smul,
    star_trivial,conjTranspose_one]

lemma center_bound (L : Fin 3 → Mat a a) (r : ℝ) (hr : r^2 = 2)
    (hl : ∀ i, ∀ X : Mat a b, q (L i*X) ≤ 256*q X)
    (X : Mat a b) : q (center L r * X) ≤ 10000*q X := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl i X)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h
  rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sum_mul]
  apply (qsub_le _ _).trans
  rw [qscale,hr]
  linarith only [h,sum3 (fun i => L i*X),nn X]

lemma center_close (L : Fin 3 → Mat a a) (r : ℝ) (hr : r^2 = 2)
    (S : Mat a b) (C : Fin 3 → Mat a b) (e : Fin 3 → ℝ)
    (hl : ∀ i, q (L i*S-r•C i) ≤ 4096*e i) :
    q (center L r * S) ≤ 24576*(∑ i,e i)+4*q ((∑ i, C i)-S) := by
  have eq : center L r * S = (∑ i, (L i*S-r•C i))-r•(S-∑ i,C i) := by
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sum_mul,
      Finset.sum_sub_distrib,← Finset.smul_sum,smul_sub]
    abel
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl i)
  rw [← Finset.mul_sum] at h
  rw [eq]
  apply (qsub_le _ _).trans
  rw [qscale,hr,qsub S,qsub _ S,flip S]
  linarith only [h,sum3 (fun i => L i*S-r•C i)]

lemma total_side (Z : Fin 3 → Mat a a) (A : Mat a a) (J : Fin 3 → Mat b b)
    (S : Mat a b) (R h : ℝ) (hs : q S=1)
    (hz : ∀ i, Positive (Z i) b)
    (hzs : ∑ i, Z i = 1-h • A)
    (hA : Aᴴ=A) (hj : ∀ i, (J i)ᴴ=J i)
    (oa : ∀ X : Mat a b, q (A*X) ≤ 10000*q X)
    (oj : ∀ i, ∀ X : Mat a b, q (X*J i) ≤ 1024*q X)
    (hh : 0 ≤ h) (ht : h ≤ 1)
    (hR : 0 ≤ R) (ha : q (A*S) ≤ 10^7*R)
    (hu : ∀ i, q (Z i*S*J i) ≤ 64*R)
    (hv : ∀ i, q (S-Z i*S-S*J i) ≤ 10000*R) :
    ∑ i, (q (Z i*S)-2*ip S (Z i*S)) ≤ -1+h*(10^12*R) := by
  have hsum : ∑ i, Z i*S = S-h • (A*S) := by
    rw [← Matrix.sum_mul,hzs,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  have htr (i : Fin 3) : ip (Z i*S) (A*S)-ip (Z i*S) (A*(Z i*S)) ≤ 10^11*R := by
    have t := transfer (Z i) A (J i) S R hA (hj i) oa (oj i) hR ha (hu i) (hv i)
    rw [left hA,Matrix.mul_sub,minus] at t
    exact t
  have tr := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => htr i)
  rw [Finset.sum_sub_distrib,← ip_sum,hsum,minusL,scL,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at tr
  have ha' : h * ip (A*S) (A*S) ≤ 10^7*R :=
    (mul_le_of_le_one_left (nn _) ht).trans ha
  have bd : ip S (A*S) - (∑ i, ip (Z i*S) (A*(Z i*S))) ≤ 10^12*R := by
    linarith only [tr,ha',hR]
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cubic Z A h hz hzs S i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← ips,hsum,minus,sc] at t
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← ips,hsum,minus,sc]
  unfold q at hs
  linarith only [hs,t,mul_le_mul_of_nonneg_left bd hh]

end LW.Finite

end

noncomputable section
namespace LW.Finite
open Matrix
variable {a b : ℕ}

def delta (S C : Mat a b) (Z : Mat a a) (U : Mat b b) :=
  C-S+Z*S+S*U

lemma delta_adj (S C : Mat a b) (Z : Mat a a) (U : Mat b b)
    (hz : Zᴴ=Z) (hu : Uᴴ=U) :
    (delta S C Z U)ᴴ = delta Sᴴ Cᴴ U Z := by
  simp only [delta,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,hz,hu]
  abel

lemma residual (S C : Mat a b) (Z : Mat a a) (U : Mat b b)
    (hs : q S=1) (hc : ip C S=q C) (hz : ip C (Z*S)=0) (hu : ip C (S*U)=0) :
    q (delta S C Z U) = 1-q C + (q (Z*S)-2*ip S (Z*S)) +
      (q (S*U)-2*ip S (S*U)) + 2*ip (Z*S) (S*U) := by
  rw [delta,qadd,qadd,qsub,plusL,minusL,minusL,hs,hc,hz,hu]
  ring

lemma small_centers (S : Mat a b) (C : Fin 3 → Mat a b)
    (L Z : Fin 3 → Mat a a) (M U : Fin 3 → Mat b b)
    (r h : ℝ) (e : Fin 3 → ℝ)
    (hr : r^2 = 2) (hh : 0 ≤ h) (ht : h ≤ 1/100)
    (he : ∀ i, 0 ≤ e i)
    (hl : ∀ i, q (L i*S-r•C i) ≤ 4096*e i)
    (hm : ∀ i, q (M i*Sᴴ-r•(C i)ᴴ) ≤ 4096*e i)
    (hz : (∑ i, Z i)=1-h • center L r)
    (hu : (∑ i, U i)=1-h • center M r)
    (hM : (center M r)ᴴ=center M r) :
    let t := 10^7*((∑ i, q (delta S (C i) (Z i) (U i)))+∑ i, e i)
    q (center L r*S) ≤ t ∧ q (center M r*Sᴴ) ≤ t := by
  let A := center L r
  let B := center M r
  let d := fun i => delta S (C i) (Z i) (U i)
  let D := ∑ i, q (d i)
  let E := ∑ i, e i
  have p := center_close L r hr S C e hl
  have u := center_close M r hr Sᴴ (fun i => (C i)ᴴ) e hm
  rw [← conjTranspose_sum,← conjTranspose_sub,qadj] at u
  have eq : (∑ i, C i)-S=(∑ i, d i)+h•(A*S)+h•(S*B) := by
    simp only [d,delta,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Matrix.sum_mul,
      ← Matrix.mul_sum,hz,hu,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,A,B]
    abel
  have b' : q (S*B)=q (B*Sᴴ) := by
    rw [← qadj (S*B),conjTranspose_mul,show Bᴴ=B from hM]
  have v := qtriple (∑ i,d i) (h•(A*S)) (h•(S*B))
  rw [← eq,qscale,qscale,b'] at v
  have cap : h^2 ≤ 1/10000 := by nlinarith
  have a' := mul_le_mul_of_nonneg_right cap (nn (A*S))
  have b'' := mul_le_mul_of_nonneg_right cap (nn (B*Sᴴ))
  have nd : 0 ≤ D := Finset.sum_nonneg fun _ _ => nn _
  have ne : 0 ≤ E := Finset.sum_nonneg fun i _ => he i
  change q (A*S) ≤ 24576*E+_ at p
  change q (B*Sᴴ) ≤ 24576*E+_ at u
  have su : q (∑ i, d i) ≤ 3*D := sum3 d
  change q (A*S) ≤ 10^7*(D+E) ∧ q (B*Sᴴ) ≤ 10^7*(D+E)
  constructor <;> linarith only [p,u,v,su,nd,ne,a',b'']

lemma absorb (h D E w : ℝ) (hh : 0 ≤ h) (ht : h ≤ 1/10^16)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hw : E ≤ 2*w-2)
    (hD : D ≤ 1-w+2*h*(10^12*(D+E))+4*h^2*E) : E=0 := by
  have h2 : h^2 ≤ 1/100 := by nlinarith
  linarith only [hD,hw,hd,he,mul_le_mul_of_nonneg_right h2 he,
    mul_le_mul_of_nonneg_right ht (add_nonneg hd he)]

end LW.Finite

end

-- Combine the two estimates on the state and its adjoint.
noncomputable section
namespace LW.Finite
open Matrix
variable {a b : ℕ}

def aux (U M : Mat a a) (r : ℝ) := U + r⁻¹ • M

structure Half (S C : Mat a b) (L Z : Mat a a) (M U : Mat b b) (r e : ℝ) : Prop where
  pos : Positive Z b
  herm : Lᴴ=L
  bound : ∀ X : Mat a b, q (L*X) ≤ 256*q X
  small : q (L*S-r•C) ≤ 4096*e
  orth : ip C (Z*S) = 0
  auxh : (aux U M r)ᴴ=aux U M r
  auxb : ∀ X : Mat a b, q (X*aux U M r) ≤ 1024*q X
  pair : q (Z*S*aux U M r) ≤ 64*e

lemma v_close (S C : Mat a b) (Z : Mat a a) (M U : Mat b b) (r R : ℝ)
    (hr : r^2=2)
    (hd : q (delta S C Z U) ≤ R) (hm : q (M*Sᴴ-r•Cᴴ) ≤ 4096*R)
    (hmh : Mᴴ=M) :
    q (S-Z*S-S*aux U M r) ≤ 10000*R := by
  have rp : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have hR := (nn _).trans hd
  have hj : q (r⁻¹•(r•Cᴴ - M*Sᴴ)) ≤ 4096*R := by
    rw [qscale,inv_pow,hr,qsub,flip]
    rw [qsub] at hm
    linarith only [hR,hm]
  rw [← qadj (r⁻¹•(r•Cᴴ-M*Sᴴ)),conjTranspose_smul,conjTranspose_sub,conjTranspose_smul,
    conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,hmh,
    star_trivial,star_trivial,smul_sub,smul_smul,inv_mul_cancel₀ rp,one_smul] at hj
  have eq : S-Z*S-S*aux U M r = (C-r⁻¹•(S*M))-delta S C Z U := by
    rw [aux,delta,Matrix.mul_add,Matrix.mul_smul]; abel
  rw [eq]
  linarith only [qsub_le (C-r⁻¹•(S*M)) (delta S C Z U),hj,hd,hR]

lemma by_side (S : Mat a b) (C : Fin 3 → Mat a b)
    (L Z : Fin 3 → Mat a a) (M U : Fin 3 → Mat b b)
    (r h R : ℝ) (e : Fin 3 → ℝ)
    (hs : q S=1) (hr : r^2=2) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hz : (∑ i, Z i)=1-h • center L r)
    (f : ∀ i, Half S (C i) (L i) (Z i) (M i) (U i) r (e i))
    (g : ∀ i, Half Sᴴ (C i)ᴴ (M i) (U i) (L i) (Z i) r (e i))
    (hR : 0 ≤ R)
    (he : ∀ i, e i ≤ R)
    (hd : ∀ i, q (delta S (C i) (Z i) (U i)) ≤ R)
    (ha : q (center L r*S) ≤ 10^7*R) :
    ∑ i, (q (Z i*S)-2*ip S (Z i*S)) ≤ -1+h*(10^12*R) := by
  apply total_side Z (center L r) (fun i => aux (U i) (M i) r) S R h hs
    (fun i => (f i).pos) hz (center_h L r (fun i => (f i).herm))
    (fun i => (f i).auxh) (center_bound L r hr (fun i => (f i).bound))
    (fun i => (f i).auxb) hh ht hR ha
  · exact fun i => (f i).pair.trans (by gcongr; exact he i)
  exact fun i => v_close S (C i) (Z i) (M i) (U i) r R hr (hd i)
    ((g i).small.trans (by gcongr; exact he i)) (g i).herm

lemma joint (S : Mat a b) (C : Fin 3 → Mat a b)
    (L Z : Fin 3 → Mat a a) (M U : Fin 3 → Mat b b)
    (r h : ℝ) (e : Fin 3 → ℝ)
    (hs : q S=1) (hr : r^2=2) (hh : 0 ≤ h) (ht : h ≤ 1/10^16)
    (hz : (∑ i, Z i)=1-h • center L r)
    (hu : (∑ i, U i)=1-h • center M r)
    (f : ∀ i, Half S (C i) (L i) (Z i) (M i) (U i) r (e i))
    (g : ∀ i, Half Sᴴ (C i)ᴴ (M i) (U i) (L i) (Z i) r (e i))
    (hc : ∀ i, ip (C i) S = q (C i))
    (co : ∀ i, ip (Z i*S) (S*U i) ≤ 2*h^2*e i)
    (he : ∀ i, 0 ≤ e i) (hw : ∑ i,e i ≤ 2*(∑ i,q (C i))-2) :
    ∑ i,e i = 0 := by
  let d := fun i => delta S (C i) (Z i) (U i)
  let D := ∑ i, q (d i)
  let E := ∑ i,e i
  have d0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => nn _
  have e0 : 0 ≤ E := Finset.sum_nonneg fun i _ => he i
  have hR := add_nonneg d0 e0
  have ce (i : Fin 3) : e i ≤ D+E :=
    (Finset.single_le_sum (fun k _ => he k) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left d0)
  have cd (i : Fin 3) : q (d i) ≤ D+E :=
    (Finset.single_le_sum (f:=fun k => q (d k)) (fun _ _ => nn _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right e0)
  have scs := small_centers S C L Z M U r h e hr hh (by linarith) he
    (fun i => (f i).small) (fun i => (g i).small) hz hu
    (center_h M r (fun i => (g i).herm))
  have h1 : h ≤ 1 := by linarith
  have sa := by_side S C L Z M U r h (D+E) e hs hr hh h1 hz f g hR ce cd scs.1
  have cd' (i : Fin 3) : q (delta Sᴴ (C i)ᴴ (U i) (Z i)) ≤ D+E := by
    rw [← delta_adj S (C i) (Z i) (U i) (f i).pos.1 (g i).pos.1,qadj]
    exact cd i
  have sb := by_side Sᴴ (fun i => (C i)ᴴ) M U L Z r h (D+E) e
    (by rw [qadj,hs]) hr hh h1 hu g (by simpa only [conjTranspose_conjTranspose] using f)
    hR ce cd' scs.2
  have adj (i : Fin 3) : U i*Sᴴ = (S*U i)ᴴ := by rw [conjTranspose_mul,(g i).pos.1]
  simp only [adj,qadj,ip_adj] at sb
  have eq (i : Fin 3) : q (d i) = 1-q (C i) + (q (Z i*S)-2*ip S (Z i*S)) +
      (q (S*U i)-2*ip S (S*U i)) + 2*ip (Z i*S) (S*U i) := by
    apply residual S (C i) (Z i) (U i) hs (hc i) (f i).orth
    have v := (g i).orth
    rw [adj,ip_adj] at v
    exact v
  have dat : D = 3-(∑ i, q (C i)) + (∑ i, (q (Z i*S)-2*ip S (Z i*S))) +
      (∑ i, (q (S*U i)-2*ip S (S*U i))) + 2*(∑ i,ip (Z i*S) (S*U i)) := by
    unfold D
    simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => co i)
  rw [← Finset.mul_sum] at u
  apply absorb h D E (∑ i, q (C i)) hh ht d0 e0 hw
  change _ ≤ 2*h^2*E at u
  linarith only [sa,sb,u,dat]

end LW.Finite

end
