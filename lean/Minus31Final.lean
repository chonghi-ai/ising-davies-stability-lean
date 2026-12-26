import Minus31Core
import Plus31Outer

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

theorem minus_free {d N R : ℕ} {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 0 < N)
    (he : R = 4*N^2) (hv : Fintype.card (Vertex d R) < 2^N)
    (hg : 2*(d:ℝ)*Real.log (max 1 (FK.act K) * (Fintype.card (Label d R) + (1:ℝ))) ≤ h*N) :
    Light.free d (2*N^2) K h - cubeMean d K h 1 R false ≤
      2 * (((R:ℝ)+1)*(Fintype.card (Vertex d R)+(1:ℝ))*Real.exp (-h*N^2)) := by
  have ht : 2*N^2 ≤ R := by omega
  rw [← Light.free_mean d ht,← Light.minus_mean d R hK]
  exact negative hK hh hn he hv hg

end
end IsingStability.Stopped.Susc.Free.SL.Minus
