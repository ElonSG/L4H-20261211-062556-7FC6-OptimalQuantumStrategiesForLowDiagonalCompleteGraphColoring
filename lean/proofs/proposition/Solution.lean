import Target
import Better

open LW

-- At the chosen bias every finite strategy admits a strict improvement.
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hyp
  obtain ⟨construct,optimal⟩ := hyp
  let n : ℕ := 10^18
  have hn : 10^18 ≤ n := le_rfl
  have d := LW.Finite.parameters hn
  have hp := diagonalBias_range (by omega : 32 ≤ n) (√2) d.rl d.ru
  let p := diagonalBias n (√2)
  have h : 2 ≤ (3:ℕ) ∧ 3 < n ∧ 0 < p ∧ p <
      (2*(n:ℝ)-((3:ℕ):ℝ))/((((3:ℕ):ℝ)+2)*(n:ℝ)-2*((3:ℕ):ℝ)) :=
    ⟨by decide,by omega,hp.1,by simpa only [Nat.cast_ofNat] using hp.2.2⟩
  have t := optimal n 3 p h
  generalize construct n 3 p h = s at t
  obtain ⟨a,b,ψ,A,B⟩ := s
  obtain ⟨⟨ha,hb,hs,⟨a1,a2,a3,a4⟩,⟨b1,b2,b3,b4⟩⟩,best⟩ := t
  let S := Matrix.of (fun i j => ψ (i,j))
  have hq : q S = 1 := by
    simpa only [formula,S,Matrix.of_apply,Fintype.sum_prod_type] using hs
  let g : Play n := ⟨a,b,S,A,B,ha,hb,hq,
    fun x => ⟨fun k => ⟨a1 x k,a2 x k⟩,a3 x,a4 x⟩,
    fun y => ⟨fun k => ⟨b1 y k,b2 y k⟩,b3 y,b4 y⟩⟩
  obtain ⟨w,hw⟩ := LW.Finite.better hn g
  apply hw.not_ge
  apply best ⟨w.a,w.b,(fun ij => w.S ij.1 ij.2),w.P,w.R⟩
  exact ⟨w.ha,w.hb,by simpa only [formula,Fintype.sum_prod_type] using w.hS,
    ⟨fun x k => ((w.hP x).1 k).1,fun x k => ((w.hP x).1 k).2,
      fun x => (w.hP x).2.1, fun x => (w.hP x).2.2⟩,
    ⟨fun x k => ((w.hR x).1 k).1,fun x k => ((w.hR x).1 k).2,
      fun x => (w.hR x).2.1, fun x => (w.hR x).2.2⟩⟩
