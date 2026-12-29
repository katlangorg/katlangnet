import Proofs.M4.RowlessCatalogue
import Proofs.M4.IdleSource

/-! No new source or splice is required for a real pending write.
Each write has a corresponding entry in the final list. Catalogue
transport needs separation only between waiting and native bodies. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

variable {v u : graph.Graph} {s : modules.source.Modules} {p : prelude.Prelude}
    {ops : Slice prelude.Operation}

theorem Unfetched.history (walk : Unfetched v s u) (rs : List Resource) :
    History rs s v u [] s.splices.val := by
  obtain ⟨_,embed,_,steps⟩ := walk.flags
  rw [walk.splices]
  exact steps.history (.words .base embed) (fun _ mem => mem)

theorem Unfetched.after (walk : Unfetched v s u) :
    u.bodies.val.length = v.bodies.val.length ∧ Words.Indexed u.names := by
  obtain ⟨_,_,valid,steps⟩ := walk.flags
  obtain ⟨names,_,_,size,_⟩ := steps.fields
  exact ⟨size,by rw [names];exact valid⟩

theorem Unfetched.imports (walk : Unfetched v s u) (region : lower.Region)
    (d : raw.Document) : Imports s region d := by
  refine ⟨fun _ => 0,?_,?_⟩
  · simp [walk.splices]
  · simp [Recorded,walk.sources]

variable {g h : graph.Graph} {d : raw.Document} {t : Slice U16} {l : Loaded}
    {profile : reader.Profile} {policy : budget.Policy} {table : modules.source.Inputs}

/-- This test is on the pre-load graph. Its clause case excludes eager
calls by lexical reachability, independently of any loader result. -/
def SkipsFetch (v : graph.Graph) (p : prelude.Prelude) (d : raw.Document) : Prop :=
  d.diagnostics.errors ≠ 0#usize ∨ ∀ (i : graph.Instance) (a : graph.Property),
    d.root = some i → v.members.val[p.directive.val]? = some a →
      Loading.OnlyInClauses v i a.name

theorem Initial.skipped (stage : Initial t d ops g h p v)
    (room : v.names.words.val.length + Resources.count table.resources.val ≤ Usize.max)
    (skip : SkipsFetch v p d)
    (run : acquire t d profile ops policy (some table) = .ok l) :
    Acquired t d profile ops (some table) l ∧
      l.modules.requests.val = [] ∧ l.modules.sources.val = [] ∧ l.modules.splices.val = [] := by
  obtain ⟨prop,found⟩ := Configured.directive stage.catalogue
  simp only [acquire,stage.first,stage.appended,stage.root,stage.install,
    bind_ok,uncurry_apply_pair] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨base,_,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  simp only [found,diagnostics.Notices.blocked,bind_ok] at run
  obtain ⟨⟨m,a,out⟩,walk,run⟩ := returned run
  have cold := quiet_load stage.reserved.rows stage.ready.room.indexed room
    (run := walk) (by
      rcases skip with bad | inside
      · exact .inl (by simp [bad])
      exact .inr (fun i root => inside i prop root ((Admit.property_iff ..).mp found)))
  have space : a.bodies.val.length < Usize.max := by
    rw [cold.after.1]
    have := stage.ready.room.space.bodies
    omega
  obtain ⟨i,u,push,pos,kept⟩ := Configured.recovery space
  have names : u.names = a.names := by
    obtain ⟨_,slot,_⟩ := Lowering.slot a .Inferred space
    cases Result.ok_injective (slot.symm.trans push)
    rfl
  simp only [push,bind_ok,uncurry_apply_pair] at run
  obtain ⟨defer,make,run⟩ := returned run
  rw [materialization.Deferred.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  cases Result.ok_injective run
  refine ⟨⟨g,h,v,a,[],stage.first,stage.appended,rfl,rfl,stage.linked.members,
    stage.install,stage.ready.holds,stage.catalogue,cold.history _,?_,?_,cold.imports _ _,
    ?_,?_,push,pos,kept,(cold.natives stage.catalogue).later kept,?_⟩,
    cold.requests,cold.sources,cold.splices⟩
  · simp [cold.sources,cold.requests]
  · simp [cold.sources]
  · simp [Recorded,cold.sources]
  · simp [Recorded,cold.sources]
  · change Words.Identifies u.names
    rw [names]
    exact cold.after.2.identifies

end RustM4.SourceImage
