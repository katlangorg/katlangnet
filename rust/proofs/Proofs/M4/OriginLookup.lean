import Proofs.M4.Origins
import Proofs.M4.SelectionReceipt

/-! The owner walk on the table that enters settlement. Waiting clauses
do not need a separate lookup rule. The occurrence and enrollment trace
bounds the lexical chain before inspection, then its unchanged fields
transport that chain to the inspected table. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s t : scope.Scopes} {p : prelude.Prelude}

private theorem traversal {xs ys} (path : Prefix g p s xs t ys) {h}
    (ordered : Forest s.levels.val h) :
    t.levels.val.length = s.levels.val.length ∧ ∃ k, Forest t.levels.val k := by
  induction path with
  | refl => exact ⟨rfl,h,ordered⟩
  | next _ ev ih =>
    obtain ⟨size,_,prior⟩ := ih
    refine ⟨?_,ev.forest prior⟩
    cases ev with
    | shared | present | last | child => exact size
    | occurrence _ _ _ _ record =>
      obtain ⟨_,_,set⟩ := record.levels
      simp only [set,List.length_set,size]
    | openLevel _ _ registered =>
      obtain ⟨_,_,_,_,_,set,_⟩ := registered.placed
      simp only [set,List.length_set,size]

theorem Deferred.Preserved.rank {h} (same : Deferred.Preserved s t) (prior : Ranked s h) :
    Ranked t h := by
  have length : t.levels.val.length = s.levels.val.length := by
    simpa only [List.length_map] using congrArg List.length same.levels
  constructor
  intro i l read j parent
  have atI := congrArg (fun ls : List scope.Level => ls[i.val]?) same.levels
  simp only [List.getElem?_map,read,Option.map_some] at atI
  obtain ⟨old,hit,eq⟩ := Option.map_eq_some_iff.mp atI.symm
  have edge : old.parent = some j := (congrArg scope.Level.parent eq).trans parent
  rw [length]
  exact prior.link i old hit j edge

/-- Preconditions on the acquired graph, independent of successful
lookup and of the name, spelling and lookup mode to be asked for. -/
def Traversable (g : graph.Graph) (p : prelude.Prelude) (root : Option graph.Instance) : Prop :=
  ∃ base math, Outer g p base math ∧
    ∀ i, root = some i → ∃ b, g.bodies.val[i.val]? = some b ∧ SafeGraph g p i b base math

theorem built_table {entry} (bounds : Traversable g p entry)
    (call : scope.build g p entry = .ok s) :
    Directory g s ∧ Completion.ScopeOrigins g p entry s ∧ Tables s ∧
      s.levels.val.length = g.bodies.val.length ∧ ∃ k, Ranked s k := by
  obtain ⟨base,math,data,required⟩ := bounds
  cases entry with
  | none =>
    obtain ⟨t,run,h,rank⟩ := no_input data
    cases Result.ok_injective (run.symm.trans call)
    exact ⟨h.directory,⟨base,math,s,s,data,h.initial,h.names,h.inferred,h.directory,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,(Deferred.Preserved.refl s).flags⟩,h.tables,h.size,_,rank⟩
  | some i =>
    obtain ⟨b,read,safe⟩ := required i rfl
    obtain ⟨first,w,init,_,pending,run⟩ := start data read
    obtain ⟨t,done,events,tabs,dir⟩ :=
      traverse (safe first init.initial) .refl init.tables init.directory pending
    rw [run,done,bind_ok] at call
    have same := inspection_keeps_sites (s := t) (p := p) (g := g) call
    obtain ⟨size,k,rank⟩ := traversal events (init.forest data)
    have length : s.levels.val.length = t.levels.val.length := by
      simpa only [List.length_map] using congrArg List.length same.levels
    refine ⟨same.directory dir,⟨base,math,first,t,data,init.initial,init.names,init.inferred,
      init.directory,⟨b,read,events⟩,same.properties,same.captures,same.indexed,same.inferred,
      same.sites,same.order,same.regions,same.flags⟩,?_,length.trans (size.trans init.size),
      k,same.rank rank.ranked⟩
    exact ⟨same.properties.symm ▸ tabs.properties,same.captures.symm ▸ tabs.binders,
      same.inferred.symm ▸ tabs.promotions⟩

def Queries (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ spell : Spell, Function.Injective spell →
  ∀ (mode : scope.Chain) (i : graph.Instance), i.val < g.bodies.val.length →
  ∀ n, ∃ levels rs, Parents s spell mode (some i) levels ∧
    Chain s n (spell n) mode (some i) rs ∧ rs.map Row.core = levels ∧
    ∀ answer, scope.Scopes.select s i n mode = .ok answer ↔
      project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer

theorem queries {entry} (bounds : Traversable g p entry)
    (call : scope.build g p entry = .ok s) :
    Directory g s ∧ Completion.ScopeOrigins g p entry s ∧ Queries g s := by
  obtain ⟨dir,origins,tables,size,_,ranked⟩ := built_table bounds call
  exact ⟨dir,origins,fun _ inj mode i bound n =>
    resolved tables.binders tables.promotions tables.properties inj ranked mode i
      (by rwa [size]) n⟩

/-- All owner levels on the actual source input, including names with
no use in that input. No scope table or lexical chain is a hypothesis. -/
theorem source_queries {t cap profile ops policy inputs a}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (room : ¬ Loading.Over t inputs) (done : a.rewrites.complete = true) :
    ∃ d l, parser.parse t cap profile = .ok d ∧ katlang_kernel.acquire t d profile ops policy inputs = .ok l ∧
      a.facts.settled = true ∧
      ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
        (Traversable l.program l.prelude l.root →
          Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude l.root s ∧
          Queries l.program s) := by
  obtain ⟨d,l,first,_,_,_,parse,load,_,_,_,rwrt,facts,_,build,_,_,trace⟩ :=
    Applied.receipt call room
  obtain ⟨actual,eq⟩ := trace (rwrt ▸ done)
  rw [eq] at build
  exact ⟨d,l,parse,load,by rw [facts]; exact actual.settled,
    first.scopes,build,fun bounds => queries bounds build⟩

end RustM4.Ownership
