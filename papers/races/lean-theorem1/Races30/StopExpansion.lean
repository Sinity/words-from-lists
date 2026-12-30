import Races30.StopFirst
import Races30.StopRatio
import Races30.StopError
import Races30.StopPattern

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {d : ℕ} (a : Pattern (d+1))
local notation "A" => toWord a
local notation "R" => rot (d+1) A
local notation "G" => hit (d+1) (up A) (up R)
local notation "V" => typ (d+1) (up R)

/-- Uniform quantitative form of the conditional expansion in Theorem 2.
The denominator is the probability of stopping at exactly observation n. -/
theorem expansion (hk : 12 ≤ d+1) (n : ℕ) (hn : d+1 < n) :
    let k : ℝ := ((d+1 : ℕ) : ℝ)
    let x := atTime μ a (rotation a) a n
    let y := atTime μ a (rotation a) (rotation a) n
    0 < x+y ∧ |y/(x+y) - (1/2+(2 + sigma (d+1) A - epsilon (d+1) A)/(4*k))| ≤ 20/k^2 := by
  let m := n-(d+1)-1
  let scale := ((d+1)! : ℝ) / q μ (d+1) G m
  have ha := ranks_toWord a
  have hr := ha.rot (by omega)
  have ne : ¬ Same (d+1) (up A) (up R) := fun g => by
    have e := ha.eq_of_same hr g 0 (by omega)
    rw [rot_zero] at e
    have := ha.inj _ (by omega) _ (by omega) e
    omega
  have w : (law μ).real G = 2/((d+1)! : ℝ) := by
    rw [measureReal_def,law_hit μ ha.injOn hr.injOn ne]
    simp [div_eq_mul_inv]
  have h8 : 8 ≤ d+1 := by omega
  have cap : r^(d+1) * (law μ).real G ≤ r-1 := by rw [w]; exact (small h8).1
  have pos : 0 < scale := div_pos (by positivity)
    (alive μ (H := G) measurable_hit upto_hit (by omega : 0 < d+1)
      (by norm_num [r] : 1 ≤ r) cap m)
  have hx := sandwich μ h8 ha w (open_one μ (by omega) ha) m
  have hy := sandwich μ h8 hr w (rotate_one μ a (by omega)) m
  obtain ⟨p,g⟩ := conditional hk (a := 2+sigma (d+1) A) (b := epsilon (d+1) A)
    (by unfold sigma; split <;> norm_num) (by unfold sigma; split <;> norm_num)
    (by unfold epsilon; split <;> norm_num) (by unfold epsilon; split <;> norm_num) hx hy
  let x := Races.Stopping.p μ G (typ (d+1) (up A)) (m+1)
  let y := Races.Stopping.p μ G V (m+1)
  have e : 0 < x*scale + y*scale := by simpa only [x,y,scale,mul_div_assoc] using p
  rw [← add_mul] at e
  have s : 0 < x+y := pos_of_mul_pos_left e pos.le
  dsimp only
  rw [show n = m+1+(d+1) by unfold m; omega,translate,translate]
  simp only [hit,typ_congr (toWord_rotation a)]
  refine ⟨s,?_⟩
  have eq : y/(x+y) = y*scale/(x*scale+y*scale) := by
    rw [← add_mul,mul_div_mul_right _ _ pos.ne']
  change |y/(x+y) - _| ≤ _
  rw [eq]
  simpa only [x,y,scale,mul_div_assoc] using g

#print axioms expansion
end Races.Stopping
