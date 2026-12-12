-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.FockSpace.EvninQuantumSector

theorem wishpool_solution : wishpool_target_prop := by
  intro σ hσ N M hSector
  have upstream :=
    D5.S3.Quantum.FockSpace.EvninQuantumSector.top_finite_sector_eigenvalue
  unfold D5.S3.Quantum.FockSpace.EvninQuantumSector.claim at upstream
  exact (@upstream σ hσ N M hSector).2.1
