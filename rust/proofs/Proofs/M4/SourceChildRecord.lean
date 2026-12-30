import Proofs.M4.SourceWaitingFiles

/-! A request remains paired with the file it opened, including
through updates to the imports of that file. No cache hit starts a
second completion. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {word : List U16} {x : Step}

theorem WaitingFiles.initial (first : Departure price o l g n tasks) : WaitingFiles o l g tasks := by
  cases first with
  | start =>
    intro r u errors mem
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq

theorem WaitingFiles.work (prior : WaitingFiles o l g todo) (w : walk.Pending Step) :
    WaitingFiles o {l with work := w} g todo := by
  intro r u errors mem
  obtain ⟨s,id,e⟩ := prior r u errors mem
  exact ⟨s,id,e.entry,e.root,⟨e.target.key,e.target.url,e.target.reply⟩,e.request⟩

theorem WaitingFiles.issued (prior : WaitingFiles o k h todo)
    (registry : Registry o.table l)
    (sel : Selected l g o.table r.literal r.target word item)
    (keys : k.targets = l.targets) (words : Words.Embeds g.names h.names)
    (issued : Issued l g r item k h out todo tasks) : WaitingFiles o k h tasks := by
  cases issued with
  | unchanged => exact prior
  | @child room text v s sources arena root a left held xs _ _ _ _ response saved _ _ _ _ _ read =>
    let t := installed g (Imported.next l) s root
    have url : r.target.url = t.url := (congrArg modules.source.Source.url saved.entry).symm
    have body : t.text = text := congrArg modules.source.Source.text saved.entry
    have canonical := sel.canonical registry url (by rw [body]; exact response)
    have fresh : FileAt o k h r (Imported.next l) t root := by
      refine ⟨read,rfl,⟨by rw [keys]; exact canonical.key,url,canonical.reply⟩,?_⟩
      obtain ⟨w,form,old,_⟩ := sel.written
      obtain ⟨resource,atIndex,spell,choice⟩ := sel.chosen
      exact ⟨w,word,form,words _ _ old,resource,atIndex,words _ _ spell,choice⟩
    apply WaitingFiles.visits
    intro req u e mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ⟨t,root,fresh⟩
    exact prior _ _ _ tail

theorem WaitingFiles.after (prior : WaitingFiles o l g (x :: todo))
    (before : Walking price o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : WaitingFiles o k h tasks := by
  have later := step.retained before
  have words := step.words
  have tail := prior.tail (h := h) later words
  cases step with
  | refused | deferred | cached | closed => exact tail
  | @fresh c y t word record _ _ _ _ _ sel _ fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    exact tail.issued (r := requestAt l c y t) before.registry sel later.keys words
      (issued_stack room fetch)

theorem Journey.files (path : Journey price o l g n units tasks) : WaitingFiles o l g tasks := by
  induction path with
  | beginAt first => exact WaitingFiles.initial first
  | advance _ before _ _ _ _ _ change _ _ ih =>
    exact (ih.work _).after (before.work _) change

end RustM4.SourceAdmission.SourceBranches
