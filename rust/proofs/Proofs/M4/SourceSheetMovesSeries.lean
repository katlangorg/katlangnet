import Proofs.M4.SourceSheetMovesEdition

/-! The order returned by selection. An occurrence's old address
stays usable when the next owner is processed. A paid body with
ordinary uses cannot consume another meter tick inside its loop. -/

namespace RustM4.Sheet.SourceSheetMoves.Pages

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open signature (Selection)
open rewrite (Rewrites)

variable {s : scope.Scopes} {sel : Selection} {w w' : Rewrites} {id : graph.Instance}
  {meter clock : budget.Meter} {l : scope.Level} {x : graph.Algorithm}
variable {f : «structure».Facts} {vs : alloc.vec.Vec graph.Node} {p : graph.Patterns}
  {ids : List graph.Instance}

def Seen (sel : Selection) (ids : List graph.Instance) (i : graph.Node) :=
  ∃ id ∈ ids, i ∈ sequence sel id

structure Series (b g : graph.Graph) (m : overlay.Map) (sel : Selection)
    (ids : List graph.Instance) (h : graph.Graph) (u : overlay.Map) : Prop where
  growth : Growth g h (3140001 * ids.length) (4710001 * ids.length)
  done : ∀ i ∈ ids, WrittenBody b h sel i u
  fixed : ∀ i : graph.Node, i.val < b.nodes.val.length → ¬Seen sel ids i →
    dest u i = dest m i
  other : ∀ j : graph.Instance, j ∉ ids → h.bodies.val[j.val]? = g.bodies.val[j.val]?

theorem Entry.low (entry : Entry b s sel f id) (hit : n ∈ sequence sel id) :
    n.val < b.nodes.val.length := by
  obtain ⟨_,_,_,_,_,_,steps⟩ := entry.body
  cases (steps _ hit).1 with
  | flat get | param get | call get | spread get => exact (List.getElem?_eq_some_iff.mp get).choose

private theorem combine (page : Entry b s sel f id)
    (one : Edition b g m sel id z v) (rest : Series b z v sel ids h u)
    (fresh : id ∉ ids) (apart : ∀ i ∈ sequence sel id, ¬Seen sel ids i) :
    Series b g m sel (id::ids) h u := by
  have stable : ∀ i ∈ sequence sel id, dest u i = dest v i :=
    fun i hit => rest.fixed _ (page.low hit) (apart _ hit)
  refine ⟨(one.growth.trans rest.growth).weaken (by simp; omega) (by simp; omega),?_,?_,?_⟩
  · intro j hit
    rcases List.mem_cons.mp hit with rfl|later
    · constructor
      · intro x get
        obtain ⟨y,read,header,ns,old,row,fixed⟩ := one.done.record x get
        obtain ⟨_,n,_,first,_,mem,_⟩ := page.body
        cases Option.some.inj (get.symm.trans first.read)
        cases same_row old first.out
        have eq := stable _ mem
        refine ⟨y,(rest.other _ fresh).trans read,⟨header.1,header.2.1,header.2.2.1,?_⟩,
          [n],old,?_,?_⟩
        · intro root vac
          obtain ⟨ps,atP,nil⟩ := header.2.2.2 root vac
          exact ⟨ps,before rest.growth.kept.patterns atP,nil⟩
        · simpa only [List.map_singleton,eq] using kept_row rest.growth.rows row
        · exact fun same => fixed (by simpa only [List.forall_mem_singleton,eq] using same)
      · intro n here
        rw [stable _ here]
        exact (one.done.copies _ here).later rest.growth fun _ hit =>
          stable _ (page.closed _ here _ hit)
      · intro n here e read spell
        exact (stable _ here).trans (one.done.names _ here _ read spell)
    exact rest.done _ later
  · intro i low away
    exact (rest.fixed _ low (by
      rintro ⟨j,mem,hit⟩
      exact away ⟨_,List.mem_cons_of_mem _ mem,hit⟩)).trans
      (one.fixed _ low fun hit => away ⟨_,List.mem_cons_self,hit⟩)
  intro j hit
  rw [List.mem_cons,not_or] at hit
  exact (rest.other _ hit.2).trans (one.other _ (Ne.symm hit.1))

private theorem paid {yes} (pay : budget.Meter.spend meter 1#usize = .ok (yes,clock)) :
    yes = true ↔ clock.failure = none := by
  rw [budget.Meter.spend] at pay
  obtain ⟨_,_,pay⟩ := returned pay
  obtain ⟨_,_,pay⟩ := returned pay
  cases Result.ok_injective pay
  simp

structure Schedule (b : graph.Graph) (s : scope.Scopes) (sel : Selection)
    (f : «structure».Facts) : Prop where
  page : ∀ i ∈ sel.system.order.val, Entry b s sel f i
  size : sel.system.order.val.length ≤ 2
  once : sel.system.order.val.Nodup
  unique : ∀ i ∈ sel.system.order.val, ∀ j ∈ sel.system.order.val,
    ∀ n ∈ sequence sel i, n ∈ sequence sel j → i = j

set_option maxHeartbeats 1300000 in
private theorem execute (plan : Schedule b s sel f) (ok : Lifting.blocked sel 0#usize = false)
    (last : clock.failure = none) :
    ∀ (ids : List graph.Instance) it g m w meter,
      Rest it ids → ids ⊆ sel.system.order.val → ids.Nodup → Stored b g m →
      (∀ id ∈ ids, g.bodies.val[id.val]? = b.bodies.val[id.val]?) →
      rewrite.prepared_loop it g m s f sel.finished sel.system.units sel.system.equations
        sel.system.earlier sel.system.uses sel.system.signatures sel.system.conflicts
        sel.system.order sel.system.rows sel.plans sel.forms sel.bundles sel.gates sel.cycles
        sel.answers sel.refusals sel.ranges sel.rounds sel.classifications sel.interrupted
        meter w = .ok (h,u,clock,w') →
      Series b g m sel ids h u ∧ w = w' := by
  intro ids
  induction ids with
  | nil =>
    intro it g m w meter tail _ _ _ _ run
    rw [rewrite.prepared_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨⟨by simpa using Growth.refl h,by simp,fun _ _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
  | cons id ids ih =>
    intro it g m w meter tail sub nd st now run
    have mem := sub (a := id) List.mem_cons_self
    have page := plan.page id mem
    obtain ⟨l,get,region,_⟩ := page.scope
    obtain ⟨next,read,tail⟩ := more tail
    rw [rewrite.prepared_loop,read,bind_ok] at run
    simp only [uncurry_apply_pair,(Configured.SourceScheduledTables.level_iff l).mpr get,
      bind_ok,region] at run
    rw [Lifting.refusal_range,bind_ok] at run
    change Lifting.blocked {sel with finished := sel.finished} 0#usize = false at ok
    simp only [ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨⟨yes,t⟩,pay,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    cases yes
    · cases Result.ok_injective run
      cases (paid pay).mpr last
    have clear := (paid pay).mp rfl
    simp only [↓reduceIte] at run
    obtain ⟨⟨a,d,v,e⟩,step,run⟩ := returned run
    obtain ⟨z,check,run⟩ := returned run
    obtain ⟨one,rfl,rfl⟩ := edition page st (now _ List.mem_cons_self) clear step check
    simp only [clear,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp nd
    have part : ids ⊆ sel.system.order.val := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨rest,rfl⟩ := ih next z v w t tail part once one.stored (fun j hit =>
      (one.other _ (by rintro rfl; contradiction)).trans (now _ (List.mem_cons_of_mem _ hit))) run
    refine ⟨combine page one rest fresh ?_,rfl⟩
    rintro n here ⟨j,later,there⟩
    exact fresh ((plan.unique id mem j (part later) _ here there).symm ▸ later)

theorem series (plan : Schedule b s sel f) (st : Stored b b m)
    (run : rewrite.apply b m s f sel meter = .ok (w,h,u,clock)) (done : w.complete = true) :
    Series b b m sel sel.system.order.val h u ∧
    ∃ init, Rewrites.empty = .ok init ∧ w = {init with complete := true} := by
  rw [rewrite.apply] at run
  obtain ⟨init,new,run⟩ := returned run
  have off : init.complete = false := by
    simp only [Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,bind_ok] at new
    cases Result.ok_injective new
    rfl
  split at run
  case isFalse => cases Result.ok_injective run; simp_all
  rw [Lifting.refusal_range,bind_ok] at run
  cases ok : Lifting.blocked sel 0#usize with
  | true =>
    rw [ok] at run
    cases Result.ok_injective run
    simp_all
  | false =>
    simp only [ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨⟨d,v,t,a⟩,call,run⟩ := returned run
    cases Result.ok_injective run
    rw [rewrite.prepared] at call
    obtain ⟨it,start,call⟩ := returned call
    have clear : clock.failure = none := by simpa using done
    obtain ⟨all,rfl⟩ := execute plan ok clear sel.system.order.val it b m init meter
      (by rw [←Result.ok_injective start]; simp [Rest]) (by exact fun _ h => h) plan.once
      st (by intros; rfl) call
    exact ⟨all,init,new,by rw [clear]; rfl⟩

end RustM4.Sheet.SourceSheetMoves.Pages
