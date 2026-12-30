import Proofs.M4.ImportCopy
import Proofs.M4.ImportLimit

/-! Exact storage of a response that has passed the length and aggregate
checks. The copied source receives the next one-based unit number, also
when the parser detects a syntax error. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 modules.acquire

abbrev Sources := Vec modules.source.Source

def next (l : Loader) : graph.Unit :=
  core.num.Usize.saturating_add (alloc.vec.Vec.len l.state.sources) 1#usize

def logged (l : Loader) (text : Vec U16) (v : Sources) :=
  let sent := charged l (alloc.vec.Vec.len text)
  {sent with state := {sent.state with sources := v}}

variable {l : Loader} {g : graph.Graph} {r : Request} {text : Vec U16} {v : Sources}

theorem next_val (space : l.state.sources.val.length < Usize.max) :
    (next l).val = l.state.sources.val.length + 1 := by
  simp [next,Structural.saturated]
  omega

theorem added {s} (space : l.state.sources.val.length < Usize.max)
    (insert : v.val = l.state.sources.val ++ [s]) :
    Recorded (logged l text v).state (next l) s ∧ Extends l.state (logged l text v).state := by
  have pos := next_val space
  refine ⟨⟨?_,?_⟩,?_,fun _ mem => mem⟩
  · intro zero
    rw [zero] at pos
    simp at pos
  · change v.val[(next l).val - 1]? = some s
    simp [pos,insert]
  intro j a earlier _
  refine ⟨a,⟨earlier.1,?_⟩,.refl _⟩
  change v.val[j.val - 1]? = some a
  rw [insert,List.getElem?_append_left (List.getElem?_eq_some_iff.mp earlier.2).choose]
  exact earlier.2

private theorem charged_origin (l : Loader) (len : Usize) (g : graph.Graph) (r : Request) :
    Loader.origin (charged l len) g r = Loader.origin l g r := by
  simp only [Loader.origin,modules.source.Modules.source,charged]

theorem accept {site} (n : reports.Reports) (room : Room)
    (len : text.val.length ≤ 2097152) (limit : l.limits.aggregate.val < Usize.max)
    (pay : l.state.aggregate.val + text.val.length ≤ l.limits.aggregate.val)
    (space : l.state.sources.val.length < Usize.max)
    (origin : Loader.origin l g r = .ok site) :
    ∃ tree, ∃ v : Sources, parser.parse (alloc.vec.Vec.deref text) l.capacity room.profile = .ok tree ∧
      v.val = l.state.sources.val ++ [received r text tree site] ∧
      Loader.accept l g n r room (alloc.vec.Vec.deref text) =
        (if tree.diagnostics.errors.val = 0 then
          Loader.parsed (logged l text v) g n r (next l) room.height
        else do
          let (k,out) ← Loader.refuse (logged l text v) n r.site (.Invalid (next l))
          Result.ok (k,g,out)) := by
  obtain ⟨tree,read,_⟩ := RustM3.source_parser (alloc.vec.Vec.deref text) l.capacity room.profile
  obtain ⟨v,push,eq⟩ := RustM2.push l.state.sources (received r text tree site) space
  have paid := charge l n r (alloc.vec.Vec.len text) false limit
  rw [ite_eq_left (show l.state.aggregate.val + (alloc.vec.Vec.len text).val ≤
    l.limits.aggregate.val from pay)] at paid
  have short : ¬ Slice.len (alloc.vec.Vec.deref text) > lexer.MAX_SOURCE := by
    simpa [lexer.MAX_SOURCE] using len
  have sent := paid.1
  have atSite := (charged_origin l (alloc.vec.Vec.len text) g r).trans origin
  refine ⟨tree,v,read,eq,?_⟩
  have same : Slice.len (alloc.vec.Vec.deref text) = alloc.vec.Vec.len text := by
    apply UScalar.eq_of_val_eq
    simp
  rw [Loader.accept,ite_eq_right short]
  simp only [same,sent,bind_ok,uncurry_apply_pair,
    ↓reduceIte,atSite,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    saved]
  unfold charged at *
  unfold received at push
  simp only [read,lift,bind_ok,diagnostics.Notices.blocked,push]
  by_cases clean : tree.diagnostics.errors = 0#usize
  · simp [clean,logged,charged,next]
  · have err : tree.diagnostics.errors.val ≠ 0 := fun eq => clean (UScalar.eq_of_val_eq eq)
    simp [clean,err,logged,charged,next]

end RustM4.SourceImage.Imported
