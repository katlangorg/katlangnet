import Proofs.M4.SourceWaitingFrames

/-! A completion needs both the written URL and the canonical target.
Extending the table of names or recording more direct imports leaves
this evidence intact. Physical reads are checked independently. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

structure FileAt (o : Origin) (l : Loader) (g : graph.Graph) (r : Request)
    (u : graph.Unit) (s : modules.source.Source) (id : graph.Instance) : Prop where
  entry : Recorded l.state u s
  root : s.root = some id
  target : Canonical o.table.resources.val l s r.target
  request : ∃ key word, r.literal.form = .Static key ∧ Words.Spells g.names key (.text word) ∧
    Resources.Match g.names o.table.resources.val word r.target

def WaitingFiles (o : Origin) (l : Loader) (g : graph.Graph) (todo : List Step) :=
  ∀ r u prior, Step.Complete r u prior ∈ todo → ∃ s id, FileAt o l g r u s id

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {u : graph.Unit} {s : modules.source.Source} {id : graph.Instance} {x : Step}

private theorem replacement_words {node holder} (edit : Replacement g h node holder id) :
    Words.Embeds g.names h.names := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> exact .refl _

theorem Effect.words (step : Effect o l g n units todo x k h out ids tasks) :
    Words.Embeds g.names h.names := by
  cases step with
  | refused => exact .refl _
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    rw [edits.fields.1]
    exact .refl _
  | fresh _ _ fetch => exact fetch_words fetch
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact .refl _
    | paid _ _ _ edit _ => exact replacement_words edit
  | closed _ _ edit _ => exact replacement_words edit

theorem FileAt.literal (file : FileAt o l g r u s id) (reads : SiteReads g r.literal) :
    FromLiteral o.table.resources.val g r.literal.node s := by
  obtain ⟨key,w,form,word,item,hit,spell,choice⟩ := file.request
  obtain ⟨a,atIndex,answer⟩ := file.target.reply
  cases Option.some.inj (hit.symm.trans atIndex)
  rw [file.target.url] at spell
  exact ⟨w,item,reads.literal key w form word,choice,spell,answer⟩

theorem FileAt.move (file : FileAt o l g r u s id) (later : RetainedBy l k x)
    (words : Words.Embeds g.names h.names) : ∃ t, FileAt o k h r u t id := by
  obtain ⟨t,read,same⟩ := later.sources _ _ file.entry
  refine ⟨t,read,same.root.trans file.root,?_,?_⟩
  · refine ⟨?_,file.target.url.trans same.url.symm,?_⟩
    · rw [later.keys,same.url]
      exact file.target.key
    rw [same.text]
    exact file.target.reply
  obtain ⟨key,w,form,word,item,hit,spell,choice⟩ := file.request
  exact ⟨key,w,form,words _ _ word,item,hit,words _ _ spell,choice⟩

theorem WaitingFiles.tail (prior : WaitingFiles o l g (x :: todo))
    (later : RetainedBy l k x) (words : Words.Embeds g.names h.names) :
    WaitingFiles o k h todo := by
  intro r u errors hit
  obtain ⟨_,id,file⟩ := prior r u errors (List.mem_cons_of_mem _ hit)
  obtain ⟨t,after⟩ := file.move (h := h) later words
  exact ⟨t,id,after⟩

theorem WaitingFiles.visits (prior : WaitingFiles o l g todo) (c : Context)
    (xs : List modules.discover.Load) : WaitingFiles o l g (Loading.visits c xs ++ todo) := by
  intro r u errors hit
  rcases List.mem_append.mp hit with left | right
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp left
    cases eq
  exact prior _ _ _ right

end RustM4.SourceAdmission.SourceBranches
