import Rigidity
import Approach
noncomputable section
namespace LW.Finite
open Matrix
variable {n : ℕ}

lemma parameters (hn : 10^18 ≤ n) : Data (√2) (((n:ℝ)-√2)⁻¹) n := by
  have s : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have p := Real.sqrt_nonneg (2:ℝ)
  have h : (10:ℝ)^18 ≤ n := by exact_mod_cast hn
  have u : √(2:ℝ) ≤ 2 := by nlinarith
  have z : 0 < (n:ℝ)-√2 := by linarith
  refine ⟨s,by nlinarith,u,inv_nonneg.mpr z.le,?_,inv_mul_cancel₀ z.ne'⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem better (hn : 10^18 ≤ n) (g : Play n) :
    ∃ w : Play n, g.prob (√2) < w.prob (√2) := by
  have d := parameters hn
  have hn' : 32 ≤ n := by omega
  have h : g.gain (√2) < 2 := by
    rw [Play.gain,← pvmScore_eq _ _ _ (fun x => (g.hP x).1) (fun y => (g.hR y).1)]
    apply strict_score _ _ ⟨fun i x => (g.hP x).1 i,fun x => (g.hP x).2.2⟩
      ⟨fun i y => pr_transpose ((g.hR y).1 i),?_⟩ g.S g.hS d
    intro y
    ext i j
    have w := congrArg (fun B : Mat g.b g.b => B j i) (g.hR y).2.2
    simpa [Matrix.sum_apply,Matrix.one_apply,eq_comm] using w
  have s := d.rs
  have p := d.rl
  obtain ⟨w,hw⟩ := Ladder.near (by omega : 6 ≤ n) (√2) (by nlinarith) (by nlinarith)
    (2-g.gain (√2)) (sub_pos.mpr h)
  refine ⟨w,?_⟩
  rw [prob_gain g hn' _ p,prob_gain w hn' _ p,add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ (coeff_pos hn' _ p d.ru)]
  linarith only [hw,s]

end LW.Finite

end
