import Proofs.M4.SourceSequence
import Proofs.M4.MemberTable
import Proofs.M4.WorkSlots
import Proofs.M4.RootReturns

/-! The source declaration scan indexes the first member for each
owner and name. A body has its row by the time its More frame is
pushed. The row stays valid through every later insertion, including
those made before the body reaches the postorder log. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

namespace SourceMemberIndex

open RustM2 Admit.Walk Access.Root
open Ownership (Aligned Entry Exact)

variable {g : graph.Graph} {s z : Admit.Walk.Order} {i : graph.Instance}
  {t u : scope.Index graph.Member}

/-- An old key needs no room, even in a full table. For a new key the
catalog push in this very call supplies the bound for Ownership.insert. -/
private theorem inserted {m : graph.Member} {key : graph.Name} {fresh}
    (ok : Aligned t) (put : scope.Index.insert t i key m = .ok (fresh,u)) :
    Aligned u ∧
    (∀ n old, Exact t i n old →
      Exact u i n (old.or (if key = n then some m else none))) ∧
    ∀ j, j ≠ i → ∀ n v, Entry u j n v ↔ Entry t j n v := by
  have effect : Aligned u ∧ ((u = t ∧ ∃ v, Entry t i key v) ∨
      ((∀ v, ¬Entry t i key v) ∧
        ∀ j n v, Entry u j n v ↔ Entry t j n v ∨ (j = i ∧ n = key ∧ v = m))) := by
    obtain ⟨k,pack,x,y⟩ := Ownership.pair i key
    obtain ⟨o,read,hit⟩ := RustM3.Names.find ok.keys k
    cases o with
    | some id =>
      change t.keys.keys.val[id.val]? = some k at hit
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      rw [ok.size] at lt
      simp [scope.Index.insert,pack,catalog.Catalog.intern,read] at put
      obtain ⟨rfl,rfl⟩ := put
      exact ⟨ok,.inl ⟨rfl,_,_,_,hit,x,y,List.getElem?_eq_getElem lt⟩⟩
    | none =>
      have step := put
      rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read,bind_ok] at step
      obtain ⟨_,intern,_⟩ := returned step
      obtain ⟨v,push,_⟩ := returned intern
      have room := v.property
      rw [appended push,List.length_append,List.length_singleton,ok.size] at room
      obtain ⟨_,_,call,valid,new,change⟩ := Ownership.insert ok i key m room
      cases Result.ok_injective (call.symm.trans put)
      refine ⟨valid,?_⟩
      cases fresh with
      | false => exact .inl ⟨change,by simpa using new⟩
      | true => exact .inr ⟨by simpa using new,change.2⟩
  obtain ⟨valid,update⟩ := effect
  rcases update with ⟨rfl,v,hit⟩ | ⟨absent,write⟩
  · refine ⟨valid,?_,fun _ _ _ _ => Iff.rfl⟩
    intro n old prior
    by_cases same : key = n
    · subst n
      have found := (prior v).mpr hit
      subst old
      exact prior
    rw [ite_eq_right same,Option.or_none]
    exact prior
  refine ⟨valid,?_,fun j ne n v => by simp [write,ne]⟩
  intro n old prior v
  by_cases same : key = n
  · subst n
    have empty : old = none := Option.ext fun x => by simp [prior x,absent]
    simp [write,absent,empty,eq_comm]
  rw [ite_eq_right same,Option.or_none,write]
  simp [prior v,Ne.symm same]

/-- Read the remaining properties in order. A previous answer wins
over the first match in the suffix. The duplicate flag is independent
of both the retained handle and the entries for all other owners. -/
private theorem scan {ms : List graph.Member} {it} (tail : Rest it ms)
    (ok : Aligned s.members) (run : admission.order.Order.record_loop it s g i = .ok z) :
    z.after = s.after ∧ Aligned z.members ∧
    (∀ n old, Exact s.members i n old →
      Exact z.members i n (old.or (HostRules.leading g ms n))) ∧
    ∀ j, j ≠ i → ∀ n v, Entry z.members j n v ↔ Entry s.members j n v := by
  induction ms generalizing it s with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,ok,fun _ _ prior => by simpa [HostRules.leading] using prior,fun _ _ _ _ => Iff.rfl⟩
  | cons m ms ih =>
    obtain ⟨k,next,rest⟩ := RustM2.more tail
    rw [admission.order.Order.record_loop,next,bind_ok] at run
    obtain ⟨p,read,run⟩ := returned run
    obtain ⟨⟨b,t⟩,put,run⟩ := returned run
    obtain ⟨valid,here,other⟩ := inserted ok put
    have step : ∃ d, admission.order.Order.record_loop k
        {s with members := t, duplicate := d} g i = .ok z := by
      cases b <;> cases h : s.duplicate <;>
        simp [core.option.Option.is_none,h] at run <;> exact ⟨_,run⟩
    obtain ⟨d,call⟩ := step
    obtain ⟨after,aligned,row,keep⟩ :=
      ih (s := {s with members := t, duplicate := d}) rest valid call
    refine ⟨after,aligned,?_,fun j ne n v => (keep j ne n v).trans (other j ne n v)⟩
    intro n old prior
    have exactRow := row n _ (here n old prior)
    rw [Option.or_assoc] at exactRow
    have stored := (Admit.property_iff ..).mp read
    by_cases same : p.name = n <;>
      simpa [HostRules.leading,stored,same] using exactRow

/-- Relate the first handle to the body read by the admission rules.
Even if the row has already been scanned, the old answer is valid. -/
private theorem declares {a : graph.Algorithm} (body : g.bodies.val[i.val]? = some a)
    (live : a.pending = false)
    (known : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (ok : Aligned t) (prior : HostRules.Declares g t i ∨ ∀ n, Exact t i n none)
    (row : ∀ n old, Exact t i n old →
      Exact u i n (old.or (HostRules.leading g a.properties.val n))) :
    HostRules.Declares g u i := by
  intro n r spec
  obtain ⟨old,_,before⟩ := Ownership.indexed ok i n
  have after := row n old before
  have eq : r = old.or (HostRules.leading g a.properties.val n) :=
    Option.ext fun v => (spec v).trans (after v).symm
  subst r
  cases old with
  | some m =>
    rcases prior with valid|empty
    · exact valid n _ before
    exact nomatch (empty n m).mpr ((before m).mp rfl)
  | none =>
    rcases HostRules.leading_declared body live known n with ⟨miss,decl⟩|⟨m,p,hit,read,_,decl⟩
    · exact .inl ⟨miss,decl⟩
    exact .inr ⟨m,p,hit,read,decl⟩

/-- Neither the optional identity write nor alias-head recording
changes the properties to scan. Native bodies reach this loop too. -/
private theorem record {a : graph.Algorithm} (body : g.bodies.val[i.val]? = some a)
    (live : a.pending = false)
    (known : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (ok : Aligned s.members)
    (prior : HostRules.Declares g s.members i ∨ ∀ n, Exact s.members i n none)
    (run : admission.order.Order.record s g i true = .ok z) :
    z.after = s.after ∧ Aligned z.members ∧ HostRules.Declares g z.members i ∧
    ∀ j, j ≠ i → ∀ n v, Entry z.members j n v ↔ Entry s.members j n v := by
  rw [admission.order.Order.record,(Admit.body_iff ..).mpr body,bind_ok] at run
  obtain ⟨⟨u,b⟩,stamp,run⟩ := returned run
  have fields : u.after = s.after ∧ u.members = s.members ∧ b.properties = a.properties := by
    simp only [↓reduceIte] at stamp
    obtain ⟨⟨_,_⟩,_,stamp⟩ := returned stamp
    obtain ⟨⟨_,_⟩,put,stamp⟩ := returned stamp
    cases Result.ok_injective stamp
    split at put
    · cases Result.ok_injective put
      exact ⟨rfl,rfl,rfl⟩
    obtain ⟨⟨_,_⟩,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    cases Result.ok_injective put
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨v,head,run⟩ := returned run
  have kept : v.after = s.after ∧ v.members = s.members := by
    cases o with
    | none =>
      cases Result.ok_injective head
      exact ⟨fields.1,fields.2.1⟩
    | some n =>
      obtain ⟨⟨_,_⟩,_,head⟩ := returned head
      cases Result.ok_injective head
      exact ⟨fields.1,fields.2.1⟩
  simp only [core.slice.Slice.iter,bind_ok,fields.2.2] at run
  have tail := rest_start (alloc.vec.Vec.deref a.properties)
  rw [deref_val] at tail
  have result := scan (s := v) (g := g) (i := i) (z := z) tail (kept.2.symm ▸ ok) run
  rw [kept.1,kept.2] at result
  obtain ⟨after,valid,row,other⟩ := result
  exact ⟨after,valid,declares body live known ok prior row,other⟩

/-- Only a More task can append a body to the postorder. Until a row
is established, its owner has no keys and no such task in any slot. -/
private def clearOf (j : graph.Instance) : Task → Prop
  | .Enter _ => True
  | .More p _ => p ≠ .Body j

private def Ready (g : graph.Graph) (s : Admit.Walk.Order) (w : Work) : Prop :=
  Aligned s.members ∧ ∀ j, HostRules.Declares g s.members j ∨
    (∀ n, Exact s.members j n none) ∧ .Body j ∉ s.after.val ∧ HoldsCells (clearOf j) w

variable {w v : Work}

private theorem enter {p : Part} (parents : g.levels.val = [])
    (tables : Host.Storage.Addressed g g.bodies.val.length) (h : Ready g s w)
    (run : admission.order.enter g s p w false = .ok (z,v)) : Ready g z v := by
  cases p with
  | Body i =>
    rw [admission.order.enter] at run
    obtain ⟨a,get,run⟩ := returned run
    have body := (Admit.body_iff ..).mp get
    have mem := List.mem_of_getElem? body
    cases pending : a.pending with
    | true =>
      have absent : a.parent = none := by
        cases eq : a.parent with
        | none => rfl
        | some k =>
          have lt := (tables.entries _ mem).2.2.2.1 k (by simp [eq])
          simp [parents] at lt
      simp only [pending,absent,↓reduceIte,Bool.false_eq_true] at run
      cases Result.ok_injective run
      exact h
    | false =>
      simp only [pending,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨t,put,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      have known : ∀ m ∈ a.properties.val, ∃ q, g.members.val[m.val]? = some q :=
        fun m hit => ⟨_,List.getElem?_eq_getElem (tables.properties _ mem m hit)⟩
      obtain ⟨after,aligned,decl,other⟩ := record body pending known h.1
        ((h.2 i).imp_right And.left) put
      refine ⟨aligned,fun j => ?_⟩
      by_cases same : j = i
      · subst j
        exact .inl decl
      rcases h.2 j with valid|⟨empty,late,free⟩
      · exact .inl (valid.keep (other j same))
      refine .inr ⟨fun n x => (empty n x).trans (other j same n x).symm,by rwa [after],?_⟩
      exact free.push (by simp [clearOf,Ne.symm same]) push
  | Level k => simp [admission.order.enter,graph.Graph.level,fetch,deref_val,parents] at run
  | Expr | Rows | Head | Patterns =>
    rw [admission.order.enter] at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨h.1,fun j => (h.2 j).imp_right ?_⟩
    rintro ⟨empty,late,free⟩
    exact ⟨empty,late,free.push (by simp [clearOf]) push⟩

private def Complete (g : graph.Graph) (s : Admit.Walk.Order) : Prop :=
  Aligned s.members ∧ ∀ j, .Body j ∈ s.after.val ∨ available g (.Body j) = false →
    HostRules.Declares g s.members j

/-- A repeated visit only updates sharing. Resuming a parent retains
its row, and finishing it transfers that obligation to the log. -/
private theorem traversal (parents : g.levels.val = [])
    (tables : Host.Storage.Addressed g g.bodies.val.length) :
    ∀ w s marks, Ready g s w →
      Returns (Complete g) (admission.order.traverse_loop w g false s marks) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s marks, Ready g s w → Returns (Complete g) (loop w s marks))
  · frame_admissible
  intro loop ih w s marks h z run
  dsimp only at run
  obtain ⟨⟨o,u⟩,pop,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    refine ⟨h.1,?_⟩
    intro j hit
    rcases h.2 j with valid|⟨empty,late,_⟩
    · exact valid
    have off := hit.resolve_left late
    intro n r spec
    have miss : r = none := Option.ext fun v => (spec v).trans (empty n v).symm
    refine .inl ⟨miss,?_⟩
    cases get : g.bodies.val[j.val]? with
    | none => simp [HostRules.declared,HostRules.body,get]
    | some a =>
      have pending : a.pending = true := by simpa [available,get] using off
      simp [HostRules.declared,HostRules.body,get,pending]
  | some task =>
    cases task with
    | Enter p =>
      have rest : Ready g s u := by
        refine ⟨h.1,fun j => (h.2 j).imp_right ?_⟩
        rintro ⟨empty,late,free⟩
        exact ⟨empty,late,(free.pop pop).2⟩
      obtain ⟨⟨_,next⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
        exact ih v t next (enter parents tables rest visit) z run
      obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
      exact ih u {s with shared := shared} next rest z run
    | More p k =>
      obtain ⟨edge,_,run⟩ := returned run
      cases edge with
      | some e =>
        obtain ⟨next,_,run⟩ := returned run
        obtain ⟨_,resume,run⟩ := returned run
        obtain ⟨v,child,run⟩ := returned run
        refine ih v s marks ⟨h.1,fun j => (h.2 j).imp_right ?_⟩ z run
        rintro ⟨empty,late,free⟩
        obtain ⟨other,tail⟩ := free.pop pop
        have resumed := tail.push (x := .More p next) other resume
        exact ⟨empty,late,resumed.push (x := .Enter e.part) trivial child⟩
      | none =>
        obtain ⟨xs,push,run⟩ := returned run
        refine ih u {s with after := xs} marks ⟨h.1,fun j => (h.2 j).imp_right ?_⟩ z run
        rintro ⟨empty,late,free⟩
        obtain ⟨other,tail⟩ := free.pop pop
        refine ⟨empty,?_,tail⟩
        change .Body j ∉ xs.val
        rw [appended push,List.mem_append,List.mem_singleton]
        exact fun hit => other (hit.resolve_left late).symm

end SourceMemberIndex

open SourceMemberIndex in
/-- The completed scan also determines lookups at skipped bodies.
There is no row to read there, and a pending owner declares nothing. -/
theorem source_member_rows {g : graph.Graph} {i : graph.Node} {s : admission.order.Order}
    (parents : g.levels.val = []) (tables : Host.Storage.Addressed g g.bodies.val.length)
    (call : admission.order.declarations g (.Expr i) = .ok s) :
    Ownership.Aligned s.members ∧ ∀ j, .Body j ∈ s.after.val ∨ available g (.Body j) = false →
      HostRules.Declares g s.members j := by
  obtain ⟨o,make,tally,len,_⟩ := Admit.Walk.initial g ⟨[],fun _ => []⟩
  simp only [admission.order.declarations,admission.order.traverse,make,walk.Pending.new,
    bind_ok] at call
  obtain ⟨marks,_,call⟩ := returned call
  obtain ⟨w,push,call⟩ := returned call
  obtain ⟨z,walk,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  have ready : Ready g o w := by
    refine ⟨tally.members.valid,fun j => .inr ⟨?_,by simp [List.length_eq_zero_iff.mp len],?_⟩⟩
    · intro n v
      refine ⟨by simp,fun hit => ?_⟩
      obtain ⟨p,hp,_⟩ := tally.members.known _ _ _ hit
      cases hp
    · exact HoldsCells.push (x := .Enter (.Expr i)) (by simp [HoldsCells]) trivial push
  exact traversal parents tables w o marks ready z walk

/-- The actual source scan returns an aligned member index. At every
submitted body it resolves precisely the first declaration of a name,
including a miss when the body has no such declaration. -/
theorem source_member_index :
    ∀ (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict)
      (i : graph.Node) (acc : Slice host.Access),
      Wrapper g id v i acc → Remaining g →
      ∀ (d : Diagram) (r : Network),
        Layout g .Evaluation d → .Expr i ∈ d.nodes →
        Below d (.Expr i) 300 → Active g i (selected g r) →
        r.nodes = d.nodes →
        (∀ p ∈ r.nodes, Children g true p (r.children p) ∧
          (r.children p).Perm (d.edges p)) →
        ∀ s, admission.order.declarations g (.Expr i) = .ok s →
          Ownership.Aligned s.members ∧
          ∀ j, HostRules.Submitted g (selected g r) (.Expr i) j →
            HostRules.Declares g s.members j := by
  intro g id v i acc facts bounds d r layout start depth active nodes edges s call
  have order := source_sequence facts bounds layout start depth active nodes edges call
  obtain ⟨xs,tour,_⟩ := order.visit
  have reached (p : Part) : p ∈ s.after.val ↔ Reached (selected g r) (.Expr i) p :=
    (order.same xs tour).mem_iff.symm.trans (tour.exact p)
  obtain ⟨aligned,names⟩ := source_member_rows facts.parents (facts.tables bounds) call
  refine ⟨aligned,?_⟩
  rintro j ⟨p,hit,owner⟩
  have eq : p = .Body j := by
    cases p <;> simp [Admit.Walk.stored,facts.parents] at owner
    subst j
    rfl
  exact names j (.inl ((reached _).mpr (eq ▸ hit)))

end RustM4.SourceAdmission
