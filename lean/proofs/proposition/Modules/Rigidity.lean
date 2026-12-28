import Pieces
-- Equality restricts the projections to the nonzero range of the state matrix.
noncomputable section
namespace LW.Finite
open Matrix
variable {a b n : ℕ} {r h : ℝ}

lemma zero_q (X : Mat a b) (h : q X ≤ 0) : X=0 := by
  ext i j
  exact Complex.normSq_eq_zero.mp (le_antisymm ((qentry X i j).trans h) (Complex.normSq_nonneg _))

lemma outside (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (S C : Mat a b) (ht : total P R (S-C) ≤ 0) :
    same P R S = same P R C ∧ total P R S = total P R C := by
  have eq (i j : Fin n) : P i*S*R j = P i*C*R j := by
    rw [← sub_eq_zero,← Matrix.sub_mul,← Matrix.mul_sub]
    apply zero_q
    apply le_trans _ ht
    unfold total
    apply le_trans _ (Finset.single_le_sum (f:=fun k => ∑ l, q (P k*(S-C)*R l))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => nn _)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f:=fun k => q (P i*(S-C)*R k)) (fun _ _ => nn _) (Finset.mem_univ j)
  simp only [same,total,eq,and_self]


lemma null_form (Z : Mat a a) (C : Mat a b) (hz : Positive Z b)
    (hc : ip C (Z*C)=0) : Z*C=0 := by
  apply zero_q
  by_contra! hq
  let X := Z*C
  let t := (ip X (Z*X)+1)/(2*q X)
  have hm : t*(2*q X)=ip X (Z*X)+1 :=
    div_mul_cancel₀ _ (by unfold X; positivity)
  have w := hz.2 (t•C-X)
  rw [Matrix.mul_sub,Matrix.mul_smul,minusL,minus,minus,scL,sc,sc,scL,
    hc,← left hz.1 C X] at w
  change 0 ≤ t*(t*0) - t*ip X X - (t*ip X X-ip X (Z*X)) at w
  unfold q at hm
  linarith only [w,hm]

lemma half_eq (S : Mat a b) (X L Z : Mat a a) (M U : Mat b b)
    (e : ℝ) (he : e=0) (d : Data r h n)
    (hz : Z=h • (X-L)) (v : Half S S L Z M U r e) :
    X*S=r•S := by
  have hne : h ≠ 0 := by intro j; have eq := d.id; rw [j,zero_mul] at eq; exact zero_ne_one eq
  have l : L*S=r•S := sub_eq_zero.mp (zero_q _ (by linarith only [v.small,he]))
  have z := null_form Z S v.pos v.orth
  rw [hz,Matrix.smul_mul,Matrix.sub_mul,l] at z
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left hne)

lemma exact_state (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) (C : Mat a b)
    (d : Data r h n) (he : 2*q C-(2*r*same P R C-total P R C)=0) :
    (∑ i, P i)*C=r•C ∧ C*(∑ i, R i)=r•C := by
  obtain ⟨T,L,Z,M,U,p⟩ := piece P R hp hr C d
  have eq : T=C := by
    have v := p.pos
    unfold loss at v
    apply sub_eq_zero.mp
    apply zero_q
    rw [qsub,p.norm]
    linarith only [v,he]
  subst T
  have es : loss P R C C r = 0 := he
  refine ⟨half_eq C _ L Z M U _ es d p.eqz p.f,?_⟩
  have t := congrArg Matrix.conjTranspose (half_eq Cᴴ _ M U L Z _ es d p.equ p.g)
  have rr : (∑ i,R i)ᴴ=∑ i,R i := by simp only [conjTranspose_sum,fun i => (hr i).1]
  rwa [conjTranspose_mul,conjTranspose_smul,conjTranspose_conjTranspose,rr,star_trivial] at t

lemma exact_pairs (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) (C : Mat a b)
    (d : Data r h n) (he : 2*q C-(2*r*same P R C-total P R C)=0)
    (l : (∑ i, P i)*C=r•C) (u : C*(∑ i, R i)=r•C) :
    ∀ i, P i*C=C*R i := by
  have ht : total P R C = 2*q C := by
    rw [sum_both P R hp hr,l,Matrix.smul_mul,u,sc,sc,← mul_assoc,← sq,d.rs]; rfl
  have hsame : same P R C = r*q C := by
    apply mul_left_cancel₀ (show r ≠ 0 by linarith only [d.rl])
    rw [← mul_assoc,← sq,d.rs]
    linarith only [ht,he]
  have rel (i : Fin n) : ip (P i*C) (C*R i)=q (P i*C*R i) := by
    rw [left (hp i).1,← Matrix.mul_assoc,qLR (hp i) (hr i)]
  have z : ∑ i,q (P i*C-C*R i) = 0 := by
    simp only [qsub,rel,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      sum_left P hp,sum_right R hr,l,u,sc]
    change r*q C+r*q C-2*same P R C=0
    rw [hsame]; ring
  intro i
  apply sub_eq_zero.mp
  apply zero_q
  exact (Finset.single_le_sum (f:=fun k => q (P k*C-C*R k))
    (fun _ _ => nn _) (Finset.mem_univ i)).trans z.le

end LW.Finite

end


noncomputable section
namespace LW.Finite
open Matrix
variable {a b n : ℕ}

lemma integral_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : V →ₗ[ℂ] V) (hf : IsIdempotentElem F) :
    LinearMap.trace ℂ V F = (Module.finrank ℂ (LinearMap.range F) : ℂ) := by
  exact ((LinearMap.isProj_range_iff_isIdempotentElem F).mpr hf).trace

lemma irrational_sum (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (C : Mat a b) (hc : 0 < q C) (hp : ∀ i, Pr (P i))
    (eq : ∀ i, P i * C = C * R i)
    (hs : (∑ i, P i) * C = (√(2:ℝ)) • C) : False := by
  let W := LinearMap.range C.toLin'
  have cn : C ≠ 0 := by
    rintro rfl
    simp [q,ip] at hc
  have ne : W ≠ ⊥ := by
    rw [show W = LinearMap.range C.toLin' from rfl,Ne,LinearMap.range_eq_bot]
    exact fun h => cn (Matrix.toLin'.injective (by rw [h,map_zero]))
  have dim : 0 < Module.finrank ℂ W := by
    rw [Nat.pos_iff_ne_zero,Ne,Module.finrank_eq_zero_iff_of_free,Submodule.subsingleton_iff_eq_bot]
    exact ne
  have keep (i : Fin n) : ∀ x ∈ W, (P i).toLin' x ∈ W := by
    rintro _ ⟨y,rfl⟩
    refine ⟨(R i).toLin' y,?_⟩
    rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,eq]
  let F (i : Fin n) : W →ₗ[ℂ] W := (P i).toLin'.restrict (keep i)
  have fi (i : Fin n) : IsIdempotentElem (F i) := by
    change F i * F i = F i
    apply LinearMap.ext; intro x
    apply Subtype.ext
    change (P i).toLin' ((P i).toLin' x) = (P i).toLin' x
    rw [← Matrix.toLin'_mul_apply,(hp i).2]
  have sm : (∑ i,F i) = ((√(2:ℝ)):ℂ) • (LinearMap.id : W →ₗ[ℂ] W) := by
    apply LinearMap.ext; intro x
    apply Subtype.ext
    rw [LinearMap.sum_apply,Submodule.coe_sum]
    change ∑ i, (P i).toLin' x = ((√(2:ℝ)):ℂ) • (x:Fin a → ℂ)
    rw [← LinearMap.sum_apply,← map_sum]
    obtain ⟨y,hy⟩ := x.property
    rw [← hy,← Matrix.toLin'_mul_apply,hs]
    have z : (√(2:ℝ)) • C = ((√(2:ℝ)):ℂ) • C := by ext; simp [Complex.real_smul]
    rw [z,map_smul,LinearMap.smul_apply]
  have tr := congrArg (LinearMap.trace ℂ W) sm
  rw [map_sum,map_smul,LinearMap.trace_id,smul_eq_mul] at tr
  let k (i : Fin n) := Module.finrank ℂ (LinearMap.range (F i))
  have v (i : Fin n) : LinearMap.trace ℂ W (F i) = (k i:ℂ) := integral_trace _ (fi i)
  simp only [v,← Nat.cast_sum] at tr
  have w := congrArg Complex.re tr
  simp only [Complex.natCast_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at w
  have irr := (irrational_natCast_mul_iff (n := Module.finrank ℂ W)).mpr
    ⟨dim.ne',irrational_sqrt_two⟩
  exact irr.ne_nat (∑ i,k i) (by rw [mul_comm]; exact w.symm)

end LW.Finite

end

noncomputable section
namespace LW.Finite
open Matrix
variable {a b n : ℕ}

lemma exact_obstruction (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) (S C : Mat a b)
    (L Z : Mat a a) (M U : Mat b b) {h : ℝ} (d : Data (√2) h n)
    (p : Piece P R S C L Z M U (√2) h)
    (hc : 0 < q C) (he : loss P R S C (√2)=0) : False := by
  obtain ⟨es,et⟩ := outside P R S C (by linarith only [he,p.off])
  rw [loss,es,et] at he
  obtain ⟨l,u⟩ := exact_state P R hp hr C d he
  exact irrational_sum P R C hc hp (exact_pairs P R hp hr C d he l u) l

theorem strict_score (P : Fam n a) (R : Fam n b) (hp : Complete P) (hr : Complete R)
    (S : Mat a b) (hs : q S=1) {h : ℝ} (d : Data (√2) h n) :
    score P R S (√2) < 2 := by
  by_contra! big
  choose C L Z M U v using fun i => piece (P i) (R i) (hp.1 i) (hr.1 i) S d
  let e := fun i => loss (P i) (R i) S (C i) (√2)
  have he (i : Fin 3) : 0 ≤ e i := (v i).pos
  have hw : ∑ i,e i ≤ 2*(∑ i,q (C i))-2 := by
    unfold e loss
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    unfold score at big
    linarith only [big]
  have hz := centers P hp L Z d (fun i => (v i).eqz)
  have hu := centers R hr M U d (fun i => (v i).equ)
  have eq := joint S C L Z M U (√2) h e hs d.rs d.hl d.hu hz hu
    (fun i => (v i).f) (fun i => (v i).g) (fun i => (v i).norm)
    (fun i => (v i).cross) he hw
  have ex : ∃ i, 0 < q (C i) := by
    by_contra! hq
    linarith only [hw,eq,Finset.sum_nonpos (s:=Finset.univ) (fun i _ => hq i)]
  obtain ⟨i,hi⟩ := ex
  have ei : e i = 0 := le_antisymm ((Finset.single_le_sum (fun j _ => he j)
    (Finset.mem_univ i)).trans eq.le) (he i)
  exact exact_obstruction (P i) (R i) (hp.1 i) (hr.1 i) S (C i) (L i) (Z i)
    (M i) (U i) d (v i) hi ei

end LW.Finite

end
