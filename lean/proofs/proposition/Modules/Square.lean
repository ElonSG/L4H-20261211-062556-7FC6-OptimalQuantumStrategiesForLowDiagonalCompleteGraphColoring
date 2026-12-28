import Cubic
namespace LowWeight
noncomputable section

def harm (x y : ℝ) : ℝ := 2*x*y/(x+y)
def gain (r x y : ℝ) : ℝ := 2*r*harm x y-x*y

theorem hm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ harm x y ∧ harm x y ≤ (x+y)/2 ∧ harm x y*(x+y) = 2*x*y := by
  refine ⟨by unfold harm; positivity,?_⟩
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have x0 : x=0 := by linarith
    have y0 : y=0 := by linarith
    simp [harm,x0,y0]
  unfold harm
  refine ⟨(div_le_iff₀ h).mpr ?_,div_mul_cancel₀ _ h.ne'⟩
  nlinarith [sq_nonneg (x-y)]

theorem decomposition (r x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r^2-gain r x y = (r-harm x y)^2 + harm x y*((x+y)/2-harm x y) := by
  unfold gain; linarith only [(hm x y hx hy).2.2]

theorem gain_le (r x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gain r x y ≤ r^2 := by
  obtain ⟨a,b,_⟩ := hm x y hx hy
  linarith only [decomposition r x y hx hy, sq_nonneg (r-harm x y),
    mul_nonneg a (sub_nonneg.mpr b)]

theorem high (r x y : ℝ) (hr : r ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 16 ≤ x+y) :
    gain r x y ≤ -(x*y)/2 ∧ harm x y ≤ x*y/8 := by
  have h16 := hh
  have h := hm x y hx hy
  have g := mul_le_mul_of_nonneg_left h16 h.1
  unfold gain
  constructor <;> linarith only [h.2.2,g,mul_le_mul_of_nonneg_right hr h.1]

theorem low (r x y : ℝ) (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 16) (hy' : y ≤ 16) :
    (x-r)^2+(y-r)^2+(x+y-2*harm x y) ≤ 4096*(r^2-gain r x y) := by
  obtain ⟨a,b,c⟩ := hm x y hx hy
  let h := harm x y
  let d := (x+y)/2-h
  have hd : 0 ≤ d := sub_nonneg.mpr b
  have hd' : d ≤ 16 := by unfold d h; linarith
  have h0 : 0 ≤ h := a
  have diff : (x-y)^2 = 2*(x+y)*d := by
    unfold d h; linarith only [c]
  have bd : (x-y)^2 ≤ 64*d := by rw [diff]; nlinarith
  have u : (r-h)^2 ≤ r^2-gain r x y := by
    rw [decomposition r x y hx hy]
    exact le_add_of_nonneg_right (mul_nonneg a hd)
  have v : ((x+y)/2-r)^2 ≤ 2*d^2+2*(r-h)^2 := by
    unfold d; nlinarith [sq_nonneg ((x+y)/2-h+(r-h))]
  have fe : (x-r)^2+(y-r)^2=(x-y)^2/2+2*((x+y)/2-r)^2 := by ring
  have sharp : d ≤ 32*(r^2-gain r x y) := by
    rw [decomposition r x y hx hy]
    change d ≤ 32*((r-h)^2+h*d)
    rcases le_or_gt (1/4:ℝ) h with hp|hp
    · nlinarith [sq_nonneg (r-h)]
    nlinarith [mul_nonneg h0 hd, show 3/4 ≤ r-h by linarith]
  have dd : d^2 ≤ 16*d := by nlinarith
  have hh : x+y-2*harm x y=2*d := by unfold d h; ring
  linarith only [bd,u,v,fe,sharp,dd,hh,hd]

lemma split (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ u v : ℝ, u+v=1 ∧ 2*(x*u^2+y*v^2)=harm x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have x0 : x=0 := by linarith
    have y0 : y=0 := by linarith
    exact ⟨1,0,by simp [harm,x0,y0]⟩
  refine ⟨y/(x+y),x/(x+y),?_,?_⟩
  · rw [← add_div,add_comm y x,div_self h.ne']
  · unfold harm; field_simp; ring
end
end LowWeight
open Matrix LowWeight
noncomputable section
namespace LW
variable {a b : ℕ}

abbrev Mask (a b : ℕ) := Fin a → Fin b → ℝ
def mask (S : Mat a b) (f : Mask a b) : Mat a b := fun i j => (f i j:ℂ)*S i j
def avg (S : Mat a b) (f : Mask a b) := ∑ i, ∑ j, f i j * Complex.normSq (S i j)

lemma mask_q (S : Mat a b) (f : Mask a b) :
    q (mask S f) = avg S (fun i j => (f i j)^2) := by
  simp only [formula,avg,mask,Complex.normSq_mul,Complex.normSq_ofReal,sq]

lemma mask_ip (S : Mat a b) (f g : Mask a b) :
    ip (mask S f) (mask S g) = avg S (fun i j => f i j*g i j) := by
  rw [ip_formula,avg]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp [mask,Complex.normSq_apply]
  ring

lemma mask_ip_one (S : Mat a b) (f : Mask a b) :
    ip S (mask S f) = avg S f := by
  have e := mask_ip S (fun _ _ => 1) f
  rw [show mask S (fun _ _ => 1) = S by ext; simp [mask]] at e
  simpa only [one_mul] using e

lemma mask_left (x : Fin a → ℝ) (S : Mat a b) (f : Mask a b) :
    diag x * mask S f = mask S (fun i j => x i * f i j) := by
  ext i j; simp [diag,diagonal_mul,mask,mul_assoc]
lemma mask_right (y : Fin b → ℝ) (S : Mat a b) (f : Mask a b) :
    mask S f * diag y = mask S (fun i j => y j * f i j) := by
  ext i j; simp [diag,mul_diagonal,mask]; ring
lemma mask_diff (S : Mat a b) (f g : Mask a b) (t : ℝ) :
    mask S f - t • mask S g = mask S (fun i j => f i j-t*g i j) := by
  ext i j; simp [mask,Complex.real_smul]; ring

def mass (X : Mat a a) (Y : Mat b b) (U V : Mat a b) :=
  2*(ip U (X*U)+ip V (V*Y))

end LW
end
-- Keep the square where both sums of projections have eigenvalues at most sixteen.
noncomputable section
namespace LW.Finite
open LowWeight

def lo (x : ℝ) := if x ≤ 16 then x else 0
def hi (h x : ℝ) := h*(x-lo x)
def both (x y : ℝ) : ℝ := if x ≤ 16 ∧ y ≤ 16 then 1 else 0
def cost (r x y : ℝ) := 2*(both x y)^2 - gain r x y
def weight (r h x : ℝ) := hi h x + r⁻¹*lo x

structure Data (r h N : ℝ) : Prop where
  rs : r^2=2
  rl : 1 ≤ r
  ru : r ≤ 2
  hl : 0 ≤ h
  hu : h ≤ 1/10^16
  id : h*(N-r)=1

variable {r h N x y : ℝ}

lemma lot (hx : 0 ≤ x) : 0 ≤ lo x ∧ lo x ≤ 16 ∧ lo x ≤ x := by
  unfold lo; split <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma hit (d : Data r h N) (hx : x ∈ Set.Icc (0:ℝ) N) :
    0 ≤ hi h x ∧ hi h x ≤ h*x ∧ hi h x ≤ 2 := by
  have z := lot hx.1
  have p := mul_nonneg d.hl (sub_nonneg.mpr z.2.2)
  have l := mul_nonneg d.hl z.1
  have v := mul_le_mul_of_nonneg_left hx.2 d.hl
  have u := mul_le_mul_of_nonneg_left d.ru d.hl
  unfold hi
  exact ⟨p,by linarith only [l], by linarith only [l,v,u,d.hu,d.id]⟩

lemma wt (d : Data r h N) (hx : x ∈ Set.Icc (0:ℝ) N) :
    0 ≤ weight r h x ∧ weight r h x ≤ 16 ∧ weight r h x ≤ x := by
  have z := hit d hx
  have i : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith [d.rl])
  have j : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ d.rl
  have l := mul_le_of_le_one_left hx.1 j
  have m := mul_le_of_le_one_left hx.1 (show h ≤ 1 by linarith [d.hu])
  unfold weight
  by_cases v : x ≤ 16
  · simp only [hi,lo,ite_eq_left v,sub_self,mul_zero,zero_add]
    exact ⟨mul_nonneg i hx.1,l.trans v,l⟩
  simp only [lo,ite_eq_right v,mul_zero,add_zero]
  exact ⟨z.1,by linarith [z.2.2],z.2.1.trans m⟩

lemma symmetry (r x y : ℝ) : both y x = both x y ∧ cost r y x = cost r x y := by
  have e : both y x = both x y := by simp only [both,and_comm]
  refine ⟨e,?_⟩
  rw [cost,cost,e,gain,gain,harm,harm,add_comm y x]; ring

lemma low_err (d : Data r h N) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ cost r x y ∧ (lo x-r*both x y)^2 ≤ 4096*cost r x y ∧
    (1-both x y)^2*(x*y) ≤ 2*cost r x y := by
  have p := mul_nonneg hx hy
  by_cases e : x ≤ 16 ∧ y ≤ 16
  · have z := low r x y d.rl hx hy e.1 e.2
    have w := gain_le r x y hx hy
    rw [d.rs] at z w
    simp only [cost,both,lo,ite_eq_left e,ite_eq_left e.1,one_pow,mul_one,sub_self,
      zero_pow (by decide : 2≠0),zero_mul]
    refine ⟨by linarith,?_,by linarith⟩
    linarith only [z,(hm x y hx hy).2.1,sq_nonneg (y-r)]
  have ht : 16 ≤ x+y := by
    by_contra! v
    exact e ⟨by linarith,by linarith⟩
  have z := (high r x y d.ru hx hy ht).1
  simp only [cost,both,ite_eq_right e,zero_pow (by decide : 2≠0),mul_zero,sub_zero,
    zero_sub,one_pow,one_mul]
  refine ⟨by linarith,?_,by linarith⟩
  unfold lo; split
  · next ex =>
      have l : x ≤ y := by by_contra! v; exact e ⟨ex,by linarith⟩
      linarith only [z,p,mul_le_mul_of_nonneg_left l hx]
  linarith only [z,p]

lemma hi_err (d : Data r h N) (hx : x ∈ Set.Icc (0:ℝ) N) (hy : y ∈ Set.Icc (0:ℝ) N) :
    both x y * hi h x = 0 ∧ hi h x * hi h y ≤ 2*h^2*cost r x y ∧
    (weight r h y * hi h x)^2 ≤ 64*cost r x y := by
  have l := low_err d hx.1 hy.1
  by_cases ex : x ≤ 16
  · have z : hi h x = 0 := by simp [hi,lo,ex]
    rw [z,mul_zero,zero_mul,mul_zero,zero_pow (by decide : 2≠0)]
    exact ⟨rfl,mul_nonneg (by positivity) l.1,mul_nonneg (by norm_num) l.1⟩
  have c : both x y = 0 := ite_eq_right (fun v => ex v.1)
  have b := l.2.2
  rw [c,sub_zero,one_pow,one_mul] at b
  have z := hit d hx
  have w := hit d hy
  have v := wt d hy
  have a : hi h x ≤ x := z.2.1.trans
    (mul_le_of_le_one_left hx.1 (by linarith [d.hu]))
  refine ⟨by rw [c,zero_mul],?_,?_⟩
  · calc
      _ ≤ h*x*(h*y) := mul_le_mul z.2.1 w.2.1 w.1 (z.1.trans z.2.1)
      _ = h^2*(x*y) := by ring
      _ ≤ h^2*(2*cost r x y) := mul_le_mul_of_nonneg_left b (sq_nonneg h)
      _ = _ := by ring
  have u := mul_le_mul v.2.1 z.2.2 z.1 (by norm_num)
  have t := mul_le_mul v.2.2 a z.1 hy.1
  rw [sq]
  linarith only [mul_le_mul u t (mul_nonneg v.1 z.1) (by norm_num),b]

end LW.Finite

end

noncomputable section
namespace LW.Finite
open Matrix LowWeight
variable {a b : ℕ} {r h N : ℝ}

def small (x : Fin a → ℝ) := LW.diag fun i => lo (x i)
def large (h : ℝ) (x : Fin a → ℝ) := LW.diag fun i => hi h (x i)
def square (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b) :=
    mask S (fun i j => both (x i) (y j))
def mean (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b) (r : ℝ) :=
    avg S (fun i j => cost r (x i) (y j))

lemma mulL (x : Fin a → ℝ) (S : Mat a b) :
    LW.diag x*S = mask S (fun i _ => x i) := by
  ext i j; simp [LW.diag,diagonal_mul,mask]

lemma mulR (y : Fin b → ℝ) (S : Mat a b) :
    S*LW.diag y = mask S (fun _ j => y j) := by
  ext i j; simp [LW.diag,mul_diagonal,mask,mul_comm]

lemma adjD (x : Fin a → ℝ) : (LW.diag x)ᴴ=LW.diag x := by
  ext i j
  by_cases hij : i=j
  · subst j; simp [diagAt]
  simp [LW.diag,hij,Ne.symm hij]

lemma auxD (y : Fin b → ℝ) (r h : ℝ) :
    aux (large h y) (small y) r = LW.diag (fun j => weight r h (y j)) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [aux,large,small,diagAt,weight,Complex.real_smul]
  simp [aux,large,small,LW.diag,hij]

lemma avg_le_c (S : Mat a b) (f g : Mask a b) (z : ℝ) (e : ∀ i j, f i j ≤ z*g i j) :
    avg S f ≤ z*avg S g := by
  simp only [avg,Finset.mul_sum,← mul_assoc]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (e i j) (Complex.normSq_nonneg _)

lemma avg_pos (S : Mat a b) (f : Mask a b) (e : ∀ i j, 0 ≤ f i j) : 0 ≤ avg S f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (e i j) (Complex.normSq_nonneg _)

lemma avg_const (S : Mat a b) : avg S (fun _ _ => 1) = q S := by simp [avg,formula]

lemma square_adj (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b) :
    (square x y S)ᴴ = square y x Sᴴ := by
  ext i j
  simp [square,mask,(symmetry 0 (x j) (y i)).1]

lemma mean_adj (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b) (r : ℝ) :
    mean y x Sᴴ r = mean x y S r := by
  unfold mean avg
  rw [Finset.sum_comm]
  simp only [conjTranspose_apply,Complex.star_def,Complex.normSq_conj,
    (show ∀ i j, cost r (y j) (x i) = cost r (x i) (y j) from fun i j =>
      (symmetry r (x i) (y j)).2)]

lemma diag_half (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b)
    (d : Data r h N) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) N)
    (hy : ∀ j, y j ∈ Set.Icc (0:ℝ) N)
    (e : ℝ) (he : mean x y S r ≤ e) :
    Half S (square x y S) (small x) (large h x) (small y) (large h y) r e := by
  refine ⟨⟨adjD _,?_⟩,adjD _,?_,?_,?_,?_,?_,?_⟩
  · intro X
    rw [large,mulL,mask_ip_one]
    exact avg_pos X _ (fun i _ => (hit d (hx i)).1)
  · intro X
    rw [small,mulL,mask_q,← avg_const X]
    apply avg_le_c; intro i _
    obtain ⟨l,u,_⟩ := lot (hx i).1
    nlinarith
  · rw [small,mulL,square,mask_diff,mask_q]
    exact (avg_le_c S _ _ 4096 (fun i j =>
      (low_err d (hx i).1 (hy j).1).2.1)).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  · rw [square,large,mulL,mask_ip]
    simp only [avg,show ∀ i j, both (x i) (y j)*hi h (x i) = 0 from
      fun i j => (hi_err d (hx i) (hy j)).1,zero_mul,Finset.sum_const_zero]
  · rw [auxD,adjD]
  · intro X
    rw [auxD,mulR,mask_q,← avg_const X]
    apply avg_le_c; intro _ j
    obtain ⟨l,u,_⟩ := wt d (hy j)
    nlinarith
  rw [auxD,large,mulL,mask_right,mask_q]
  exact (avg_le_c S _ _ 64 (fun i j =>
    (hi_err d (hx i) (hy j)).2.2)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

lemma diagonal_info (x : Fin a → ℝ) (y : Fin b → ℝ) (S : Mat a b)
    (d : Data r h N) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) N)
    (hy : ∀ j, y j ∈ Set.Icc (0:ℝ) N) :
    let C := square x y S
    let e := mean x y S r
    0 ≤ e ∧ ip C S = q C ∧ ip (large h x*S) (S*large h y) ≤ 2*h^2*e ∧
    ip (S-C) (LW.diag x*(S-C)*LW.diag y) ≤ 2*e := by
  intro C e
  refine ⟨avg_pos S _ (fun i j => (low_err d (hx i).1 (hy j).1).1),?_,?_,?_⟩
  · unfold C square
    rw [flip,mask_ip_one,mask_q]
    congr 1; funext i j
    simp only [both]
    split <;> norm_num
  · rw [large,large,mulL,mulR,mask_ip]
    exact avg_le_c S _ _ _ (fun i j => (hi_err d (hx i) (hy j)).2.1)
  have eq : S-C = mask S (fun i j => 1-both (x i) (y j)) := by
    ext i j; simp [C,square,mask,sub_mul]
  rw [eq,mask_left,mask_right,mask_ip]
  apply avg_le_c
  intro i j
  convert (low_err d (hx i).1 (hy j).1).2.2 using 1
  ring

end LW.Finite

end
