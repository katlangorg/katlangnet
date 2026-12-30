import Proofs.M4.ImportBlocked
import Proofs.M4.ResourceLookup

/-! Resolve a nondeferred visit against the registered resource table.
The syntax bit matters only on a cache miss. An active target is
refused before the cache and a cache hit never fetches a source. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

structure Selected (l : Loader) (g : graph.Graph) (inputs : modules.source.Inputs)
    (x : modules.discover.Load) (t : Target) (word : List U16)
    (item : SourceImage.Resource) : Prop where
  written : ∃ key, x.form = .Static key ∧ Words.Spells g.names key (.text word) ∧
    Ownership.Entry l.targets key 0#usize t
  chosen : Resources.Match g.names inputs.resources.val word t
  atIndex : inputs.resources.val[t.index.val]? = some item
  idle : l.active.val[t.index.val]? = some false

inductive Dispatch (l : Loader) (g : graph.Graph) (n : reports.Reports)
    (inputs : modules.source.Inputs) (c : Context) (x : modules.discover.Load) : Prop where
  | refusal {out} : Loader.visit l g n inputs c x = .ok (missing l,g,out) →
      Dispatch l g n inputs c x
  | fresh {t word item} : Selected l g inputs x t word item →
      l.cached.val[t.index.val]? = some none →
      Loader.visit l g n inputs c x =
        Loader.fetch l g n inputs ⟨t,x,c,Loading.origin l c x⟩ →
      Dispatch l g n inputs c x
  | reuse {t word item u} : Selected l g inputs x t word item →
      l.cached.val[t.index.val]? = some (some u) →
      Loader.visit l g n inputs c x =
        cache.Loader.hit l g n ⟨t,x,c,Loading.origin l c x⟩ u →
      Dispatch l g n inputs c x

variable {l : Loader} {g : graph.Graph} {n : reports.Reports}
    {inputs : modules.source.Inputs} {c : Context} {x : modules.discover.Load}

set_option maxHeartbeats 850000 in
private theorem choose {key}
    (targets : Resources.Complete g.names l.targets inputs.resources.val)
    (active : l.active.val.length = inputs.resources.val.length)
    (cached : l.cached.val.length = inputs.resources.val.length)
    (initial : l.joining = 0#usize) (now : x.branch = none) (static : x.form = .Static key) :
    Dispatch l g n inputs c x := by
  obtain ⟨z,lookup,found⟩ := Ownership.indexed targets.table key 0#usize
  cases z with
  | none =>
    obtain ⟨out,run,_⟩ := Imported.refusal l n (Loading.origin l c x) .Target
    refine .refusal (out := out) ?_
    simp only [Loader.visit,Loader.spelling,now,static,bind_ok,uncurry_apply_pair,
      core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false,Loading.placed,
      lookup,run]
  | some t =>
    have entry := (found t).mp rfl
    obtain ⟨word,spell,choice⟩ := targets.sound _ _ entry
    obtain ⟨item,hit,_⟩ := choice
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have ai : t.index.val < l.active.val.length := by rwa [active]
    have ci : t.index.val < l.cached.val.length := by rwa [cached]
    have read := List.getElem?_eq_getElem ai
    have status : Loader.is_active l t.index = .ok l.active.val[t.index.val] := by
      simp only [Loader.is_active,RustM4.fetch,RustM2.deref_val,read,bind_ok]
    cases flag : l.active.val[t.index.val] with
    | true =>
      rw [flag] at status
      obtain ⟨out,run,_⟩ := Imported.refusal l n (Loading.origin l c x) (.Cycle t.url)
      refine .refusal (out := out) ?_
      simp only [Loader.visit,Loader.spelling,now,static,bind_ok,uncurry_apply_pair,
        core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false,Loading.placed,
        lookup,status,ite_true,run]
    | false =>
      rw [flag] at status read
      have chosen : Selected l g inputs x t word item :=
        ⟨⟨key,static,spell,entry⟩,targets.toEntries.read spell entry,hit,read⟩
      have get := List.getElem?_eq_getElem ci
      cases slot : l.cached.val[t.index.val] with
      | none =>
        rw [slot] at get
        cases stop : l.state.syntax_blocked with
        | true =>
          refine .refusal (out := n) ?_
          simp [Loader.visit,Loader.spelling,now,static,Loading.placed,lookup,status,
            RustM4.fetch,RustM2.deref_val,get,stop,missing]
        | false =>
          have fresh : Loading.NewTarget l t := by simp [Loading.NewTarget,read,get]
          exact .fresh chosen get (Loading.eager _ _ _ _ _ _ _ now static targets.table
            entry fresh stop _)
      | some u =>
        rw [slot] at get
        refine .reuse chosen get ?_
        simp [Loader.visit,Loader.spelling,now,static,Loading.placed,lookup,status,
          RustM4.fetch,RustM2.deref_val,get,initial]

theorem dispatch (targets : Resources.Complete g.names l.targets inputs.resources.val)
    (active : l.active.val.length = inputs.resources.val.length)
    (cached : l.cached.val.length = inputs.resources.val.length)
    (initial : l.joining = 0#usize) (now : x.branch = none) :
    Dispatch l g n inputs c x := by
  let site := Loading.origin l c {x with branch := none}
  have diagnostic (issue : modules.source.Issue) :
      ∃ out, reports.Reports.error n .Loading site (.Loading issue) = .ok out :=
    Configured.report _ _ _ _ _
  obtain ⟨_,runtime⟩ := diagnostic .Runtime
  obtain ⟨_,arity⟩ := diagnostic .Arity
  obtain ⟨_,literal⟩ := diagnostic .NonLiteral
  simp only [site,Loading.origin] at runtime arity literal
  cases form : x.form
  · exact choose targets active cached initial now form
  all_goals
    have failed : ∃ out, Loader.visit l g n inputs c x = .ok (missing l,g,out) := by
      simp only [Loader.visit,Loader.spelling,now,bind_ok,uncurry_apply_pair,form,
        core.option.Option.is_none,Loading.placed,Loading.origin,runtime,arity,literal,
        Option.isNone,ite_true]
      exact ⟨_,rfl⟩
    obtain ⟨_,call⟩ := failed
    exact .refusal call

end RustM4.SourceAdmission.SourceBranches
