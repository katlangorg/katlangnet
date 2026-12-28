import Proofs.M4.SubmittedSpace
import Proofs.M4.SubmittedHistory
import Proofs.M4.HostCanonical

namespace RustM4

theorem host_verdict : HostVerdict := fun _ _ e => Host.Storage.verdict e

theorem submission_verdict : SubmissionVerdict := by
  intro qs e cap
  unfold Host.Input.Room at cap
  obtain ⟨ids,s,run,record⟩ := Host.Input.constructed qs (by omega)
  have length := record.bounded.words
  exact ⟨ids,s,run,record,by omega,fun fits _ _ pack => record.key_space cap fits pack,
    host_verdict _ _ e run.built (record.bounded.compact cap)⟩

end RustM4
