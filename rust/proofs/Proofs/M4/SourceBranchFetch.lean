import Proofs.M4.SourceBranchAppend
import Proofs.M4.ImportDispatch

/-! A fresh module only contributes new waiting sites after its source
has been parsed and lowered. Earlier sites keep the same branches.
Refusals before discovery leave the old queue intact. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {r : Request} {units ids : List graph.Unit} {todo tasks : List Step}

private theorem from_source {room text}
    (ok : Guarded g) (queued : Queued g todo) (enough : Enough l g r room text todo)
    (reply : Reply l g n r room text units todo k h out ids tasks) :
    Guarded h ∧ Queued h tasks := by
  cases reply with
  | length | aggregate | invalid | deep => exact ⟨ok,queued⟩
  | @entered s v _ arena root a _ _ _ _ stored clean fits placed _ _ _ scan _ =>
    obtain ⟨_,ready,chain,_⟩ := enough s v stored clean fits
    have read : parser.parse (alloc.vec.Vec.deref s.text) l.capacity room.profile = .ok s.tree := by
      have same : s.text = text := congrArg modules.source.Source.text stored.entry
      rw [same]
      exact stored.parsed
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) chain
    obtain ⟨lower,_,kept,_⟩ := placed.appended
    obtain ⟨fresh,move⟩ := ok.append ready.indexed fit kept.2.2.1 lower
    obtain ⟨marked,stamp⟩ := fresh.mark placed.tagged (by intro eq; cases eq)
    exact ⟨marked,Queued.discover marked scan (queued.later (move.trans stamp)).finish⟩

private theorem answered {room reply}
    (ok : Guarded g) (queued : Queued g todo)
    (space : ∀ text, reply = modules.source.Response.Source text → Enough l g r room text todo)
    (answer : Answer l g n r room units todo reply k h out ids tasks) :
    Guarded h ∧ Queued h tasks := by
  cases answer with
  | source current => exact from_source ok queued (space _ rfl) current
  | cancelled => exact ⟨ok,queued⟩
  | failed =>
    exact ⟨⟨ok.waiting,ok.arms⟩,queued⟩

theorem Guarded.fetch {item} (ok : Guarded g)
    (queued : Queued g todo) (space : FetchRoom l g r item todo)
    (step : Fetch l g n r item units todo k h out ids tasks) :
    Guarded h ∧ Queued h tasks := by
  cases step with
  | depth | count | nested => exact ⟨ok,queued⟩
  | request depth count nest sent answer =>
    refine answered ok queued ?_ answer
    intro text source
    have room := space depth count _ nest
    rw [source] at room
    exact room _ sent

end RustM4.SourceAdmission.SourceBranches
