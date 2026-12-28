import Coordinates
-- Two weighted reflections and a wrap projection give a rational sum.
noncomputable section
open Matrix
namespace LW.Ladder
variable {d : ℕ}

def flip (σ : Fin d → Fin d) (w : Fin d → ℝ) : Mat d d :=
  Matrix.of fun i j => if σ i = j then (w i : ℂ) else 0

def diag (x : Fin d → ℝ) : Mat d d := Matrix.diagonal fun j => (x j : ℂ)

theorem split (x : Fin d → ℝ) (σ : Fin d → Fin d)
    (hσ : Function.Involutive σ) (hx : ∀ i, x (σ i) = -x i)
    (hb : ∀ i, (x i)^2 ≤ 1) :
    ∃ A B : Mat d d, Pr A ∧ Pr B ∧ A+B = 1+diag x := by
  let w := fun i => Real.sqrt (1-(x i)^2)
  let X := diag x
  let Y := flip σ w
  have hX : Xᴴ=X := by
    ext i j; by_cases h : i = j
    · subst j; simp [X,diag]
    simp [X,diag,h,Ne.symm h]
  have hw (i : Fin d) : w (σ i) = w i := by simp [w,hx]
  have hY : Yᴴ=Y := by
    ext i j
    by_cases h : σ i=j
    · subst j; simp [Y,flip,hσ i,hw]
    · have h' : σ j ≠ i := fun e => h (by rw [← e,hσ j])
      simp [Y,flip,h,h']
  have hsum : X*X + Y*Y = 1 := by
    ext i j
    simp only [X,diag,Y,flip,Matrix.add_apply,diagonal_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ,ite_true, hσ i, hw]
    by_cases h : i=j
    · subst j
      have p : (w i)^2 = 1-(x i)^2 := Real.sq_sqrt (sub_nonneg.mpr (hb i))
      have t := congrArg Complex.ofReal p
      push_cast at t
      simp
      linear_combination t
    simp [h]
  have hanti : X*Y + Y*X = 0 := by
    ext i j
    simp only [X,diag,Y,flip,Matrix.add_apply,diagonal_mul,mul_diagonal,
      Matrix.of_apply, Matrix.zero_apply]
    by_cases h : σ i=j
    · subst j; simp [hx]; ring
    simp [h]
  have proj (A : Mat d d) (ha : Aᴴ=A) (he : A*A=1) : Pr ((1/2:ℝ) • (1+A)) := by
    refine ⟨by simp [ha], ?_⟩
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,he,smul_smul,show 1+A+(A+1)=(1+A)+(1+A) by abel,
      ← two_smul ℝ (1+A),smul_smul]
    norm_num
  have pl : (X+Y)*(X+Y)=1 := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    linear_combination (norm := abel) hsum + hanti
  have mi : (X-Y)*(X-Y)=1 := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    linear_combination (norm := abel) hsum - hanti
  refine ⟨_,_,proj _ (by rw [conjTranspose_add,hX,hY]) pl,
    proj _ (by rw [conjTranspose_sub,hX,hY]) mi,?_⟩
  rw [← smul_add,show 1+(X+Y)+(1+(X-Y))=(1+X)+(1+X) by abel,
    ← two_smul ℝ (1+X),smul_smul]
  norm_num [X]

end LW.Ladder

end

noncomputable section
open Matrix
namespace LW.Ladder

variable {d p : ℕ}

def turn (hp : p ≤ d) : Equiv.Perm (Fin d) where
  toFun i := if h : i.val < p then ⟨d+i.val-p,by omega⟩ else ⟨i.val-p,by omega⟩
  invFun i := if h : i.val+p < d then ⟨i.val+p,h⟩ else ⟨i.val+p-d,by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < p
    · have e : ¬ d+i.val-p+p < d := by omega
      simp [h,e]; omega
    · have e : i.val-p+p < d := by omega
      simp [h,e]; omega
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val+p < d
    · have e : ¬ i.val+p < p := by omega
      simp [h,e]
    · have e : i.val+p-d < p := by omega
      simp [h,e]; omega

theorem six (hd : 0 < d) (hp : p ≤ d) :
    ∃ P : Fin 6 → Mat d d, (∀ i, Pr (P i)) ∧
      ∑ i, P i = (3+(p:ℝ)/d) • (1 : Mat d d) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  let x : Fin d → ℝ := fun j => (2*(j.val:ℝ)+1-d)/(2*d)
  let σ : Fin d → Fin d := fun j => ⟨d-1-j.val,by omega⟩
  have hσ : Function.Involutive σ := by
    intro j; apply Fin.ext; dsimp [σ]; omega
  have hx (j : Fin d) : x (σ j) = - x j := by
    have h : ((σ j).val:ℝ)+1+(j.val:ℝ) = d := by
      exact_mod_cast (show (σ j).val+1+j.val=d by dsimp [σ]; omega)
    dsimp [x]
    rw [← neg_div]
    congr 1
    linarith
  have hb (j : Fin d) : x j ^ 2 ≤ 1 := by
    have h : (j.val:ℝ)+1 ≤ d := by exact_mod_cast j.isLt
    have h1 : -1 ≤ x j := by
      dsimp [x]; rw [le_div_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) j.val]
    have h2 : x j ≤ 1 := by dsimp [x]; rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  let e := turn hp
  let y := fun j => -x (e j)
  let τ := fun i => e.symm (σ (e i))
  have hτ : Function.Involutive τ := by
    intro j; simp [τ,hσ (e j)]
  have hy (j : Fin d) : y (τ j) = - y j := by simp [y,τ,hx]
  have hby (j : Fin d) : y j ^ 2 ≤ 1 := by simpa [y] using hb (e j)
  let z : Fin d → ℝ := fun j => if j.val < p then 1 else 0
  have diff (j : Fin d) : x j + y j + z j = (p:ℝ)/d := by
    by_cases a : j.val < p
    · have ht : (e j).val+p = d+j.val := by simp [e,turn,a]; omega
      have hu : ((e j).val:ℝ) + p = d + (j.val:ℝ) := by exact_mod_cast ht
      simp only [y,x,z,a,ite_true]
      field_simp
      linarith
    · have ht : (e j).val+p = j.val := by simp [e,turn,a]; omega
      have hu : ((e j).val:ℝ) + p = j.val := by exact_mod_cast ht
      simp only [y,x,z,a,ite_false]
      field_simp
      linarith
  have pz : Pr (diag z) := by
    constructor
    · ext i j; by_cases h : i=j
      · subst j; simp [diag]
      simp [diag,h,Ne.symm h]
    · ext i j
      by_cases h : i=j
      · subst j; by_cases b : i.val < p <;> simp [diag,z,b]
      simp [diag,h]
  obtain ⟨A,B,hA,hB,eq⟩ := split x σ hσ hx hb
  obtain ⟨C,D,hC,hD,eq'⟩ := split y τ hτ hy hby
  refine ⟨![A,B,C,D,diag z,1],?_,?_⟩
  · intro i; fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
    · exact pz
    · simp [Pr]
  · simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty,add_zero]
    rw [show A+(B+(C+(D+(diag z+1))))=(A+B)+(C+D)+(diag z+1) by abel,eq,eq']
    ext i j
    by_cases h : i=j
    · subst j
      simp [diag,Complex.real_smul]
      have e' := congrArg Complex.ofReal (diff i)
      push_cast at e'
      linear_combination e'
    simp [diag,h]

end LW.Ladder

end

-- Rescale the compressions to the Naimark complement.
noncomputable section
open Matrix
namespace LW.Ladder
variable {d : ℕ}

def liftBlock (i : Fin 6) (P : Mat d d) : Mat (6*d) d :=
  Matrix.of fun a b =>
    let p : Fin 6 × Fin d := finProdFinEquiv.symm a
    if p.1=i then P p.2 b else 0

lemma lift_mul (i : Fin 6) (P : Mat d d) (hP : Pr P) :
    liftBlock i P * P = liftBlock i P := by
  ext a b
  obtain ⟨⟨j,k⟩, rfl⟩ := (finProdFinEquiv (m:=6) (n:=d)).surjective a
  simp only [liftBlock, Matrix.mul_apply, of_apply,Equiv.symm_apply_apply]
  by_cases h : j=i
  · simpa [Matrix.mul_apply,h] using congrArg (fun A : Mat d d => A k b) hP.2
  simp [h]

lemma mul_lift (i j : Fin 6) (P Q : Mat d d) :
    (liftBlock i P)ᴴ * liftBlock j Q = if i=j then Pᴴ*Q else 0 := by
  ext a b
  rw [Matrix.mul_apply,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [liftBlock,conjTranspose_apply, of_apply,Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i=j
    · subst j; simp [Matrix.mul_apply]
    simp [h]
  · intro k _ hk; simp [hk]
  simp

theorem blocks (P : Fin 6 → Mat d d) (hP : ∀ i, Pr (P i))
    (t : ℝ) (hs : ∑ i, P i = t • (1 : Mat d d)) :
    ∃ (U : Fin 6 → Mat (6*d) (6*d)) (V : Mat (6*d) d),
    (∀ i, Pr (U i)) ∧ (∀ i j, i ≠ j → U i * U j = 0) ∧
    Vᴴ * V = t • (1 : Mat d d) ∧
    (∑ i, U i)*V=V ∧ (∀ i, U i * (V*Vᴴ) * U i = U i) ∧
    (∑ i, U i).trace = (t:ℂ)*(d:ℂ) := by
  let F := fun i => liftBlock i (P i)
  let U := fun i => F i * (F i)ᴴ
  let V := ∑ i, F i
  have self (i : Fin 6) : (F i)ᴴ * F i = P i := by
    simp only [F,mul_lift,ite_true,(hP i).1,(hP i).2]
  have mix (i j : Fin 6) (h : i ≠ j) : (F i)ᴴ * F j = 0 := by
    rw [show (F i)ᴴ * F j = _ from mul_lift _ _ _ _,ite_eq_right h]
  have m (i : Fin 6) : F i * P i = F i := lift_mul i _ (hP i)
  have orth (i : Fin 6) : (F i)ᴴ * V = P i := by
    rw [show V=∑ i,F i from rfl,Matrix.mul_sum,Finset.sum_eq_single i]
    · exact self i
    · intro j _ h; exact mix i j (Ne.symm h)
    simp
  have starU (i : Fin 6) : (U i)ᴴ=U i := by simp [U]
  have uv (i : Fin 6) : U i * V = F i := by
    rw [show U i = F i*(F i)ᴴ from rfl,Matrix.mul_assoc,orth,m]
  refine ⟨U,V,?_,?_,?_,?_,?_,?_⟩
  · intro i; refine ⟨starU i,?_⟩
    dsimp only [U]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (F i),self,m]
  · intro i j h; dsimp only [U]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (F i),mix i j h, Matrix.mul_zero, Matrix.zero_mul]
  · conv_lhs => lhs; unfold V
    rw [conjTranspose_sum, Matrix.sum_mul]
    simpa only [orth] using (show ∑ i, (F i)ᴴ*V = t • (1 : Mat d d) by simp only [orth,hs])
  · rw [Matrix.sum_mul]; simp only [uv,V]
  · intro i
    have e := congrArg Matrix.conjTranspose (uv i)
    rw [conjTranspose_mul,starU] at e
    rw [← Matrix.mul_assoc (U i) V,uv, Matrix.mul_assoc (F i) Vᴴ,e]
  · have tr (i : Fin 6) : (U i).trace = (P i).trace := by
      dsimp only [U]; rw [trace_mul_comm,self]
    rw [trace_sum]
    simp only [tr, ← trace_sum, hs,trace_smul,trace_one,Fintype.card_fin,Complex.real_smul]
end LW.Ladder

end


noncomputable section
open Matrix
namespace LW.Ladder
variable {d : ℕ}

theorem naimark (P : Fin 6 → Mat d d) (hP : ∀ i, Pr (P i))
    (t : ℝ) (ht : 1 < t) (hs : ∑ i, P i = t • (1 : Mat d d)) :
    ∃ (W : Mat (6*d) (6*d)) (A : Fin 6 → Mat (6*d) (6*d)),
      Pr W ∧ W.trace.re = (t-1)*(d:ℝ) ∧ (∀ i, Pr (A i)) ∧
      (∀ i, A i * W = A i ∧ W * A i = A i) ∧
      ∑ i, A i = (t/(t-1)) • W := by
  obtain ⟨U,V,hu,orth,hv,hUV,hblock,htr⟩ := blocks P hP t hs
  have nt : t ≠ 0 := by linarith
  have ns : t-1 ≠ 0 := by linarith
  let E := ∑ i, U i
  have ei (i : Fin 6) : U i * E = U i := by
    unfold E
    rw [Matrix.mul_sum,Finset.sum_eq_single i]
    · exact (hu i).2
    · intro j _ h; exact orth i j (Ne.symm h)
    simp
  have he : Pr E := by
    constructor
    · simp only [E,conjTranspose_sum,fun i => (hu i).1]
    · conv_lhs => lhs; unfold E
      rw [Matrix.sum_mul]; simp only [ei]; rfl
  let L := t⁻¹ • (V*Vᴴ)
  have hl : Pr L := by
    constructor
    · simp [L]
    · dsimp only [L]
      rw [Matrix.smul_mul, Matrix.mul_smul,← Matrix.mul_assoc,
        Matrix.mul_assoc V Vᴴ V,hv, Matrix.mul_smul,Matrix.mul_one,
        Matrix.smul_mul,smul_smul t⁻¹ t,inv_mul_cancel₀ nt,one_smul]
  have el : E*L=L := by
    dsimp only [L,E]
    rw [Matrix.mul_smul,← Matrix.mul_assoc,hUV]
  have le : L*E=L := by
    have eq := congrArg Matrix.conjTranspose el
    rwa [conjTranspose_mul,hl.1,he.1] at eq
  let W := E-L
  have hw : Pr W := by
    refine ⟨by simp only [W,conjTranspose_sub,he.1,hl.1],?_⟩
    dsimp only [W]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,he.2,el,le,hl.2,sub_self,sub_zero]
  have su (i : Fin 6) : U i * W * U i = (1-t⁻¹) • U i := by
    dsimp only [W,L]
    rw [Matrix.mul_sub,ei,Matrix.sub_mul,(hu i).2,Matrix.mul_smul,
      Matrix.smul_mul,hblock,sub_smul,one_smul]
  let r := t/(t-1)
  let A := fun i => r • (W*U i*W)
  have act (i : Fin 6) : A i * W = A i ∧ W * A i = A i := by
    dsimp only [A]
    constructor
    · rw [Matrix.smul_mul,Matrix.mul_assoc,hw.2]
    · rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hw.2]
  refine ⟨W,A,hw,?_,?_,act,?_⟩
  · have tl : L.trace = (d:ℂ) := by
      dsimp only [L]
      rw [trace_smul,trace_mul_comm,hv,trace_smul,smul_smul,
          inv_mul_cancel₀ nt,one_smul,trace_one,Fintype.card_fin]
    rw [show W = E-L from rfl,trace_sub,tl,show E.trace = _ from htr]
    simp; ring
  · intro i
    have hr : r*(1-t⁻¹)=1 := by dsimp [r]; field_simp
    constructor
    · simp only [A,conjTranspose_smul,conjTranspose_mul,hw.1,(hu i).1,star_trivial,Matrix.mul_assoc]
    · dsimp only [A]
      rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc (W*U i) W W,hw.2,Matrix.mul_assoc W (U i),
        Matrix.mul_assoc W,su,Matrix.mul_smul,Matrix.smul_mul,smul_smul r (1-t⁻¹),hr,one_smul,Matrix.mul_assoc W]
  · have ew : E*W=W := by dsimp only [W]; rw [Matrix.mul_sub,he.2,el]
    change ∑ i, r • (W*U i*W) = r • W
    rw [← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,Matrix.mul_assoc,ew,hw.2]
end LW.Ladder

end
