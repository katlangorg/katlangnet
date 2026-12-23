import Proofs.Driver.ScopeState

/-! Writing a declaration in one scope preserves the entire prior prefix. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

variable {x : Pat} {i : Nat}

variable {idx : Usize} {b : Syntax.Arm} {m y : Parser} {ds : List Syntax.Declaration}
  {zone : Zone} {xs : List Action}

variable {d : Syntax.Declaration} {x' : raw.Declaration}

theorem decls_snoc {xs} (h : Reads t (.declarations xs) (.declarations ds))
    (fresh : Reads t (.declaration x') (.declaration d)) :
    Reads t (.declarations (xs++[x'])) (.declarations (ds++[d])) := by
  induction xs generalizing ds with
  | nil => cases h;exact .decls_cons fresh .decls_nil
  | cons _ xs ih =>
    cases h with
    | decls_cons hd tl => exact .decls_cons hd (ih tl)

theorem heldBody (t : raw.Tree) (idx : raw.Body) (scope : raw.Scope) :
    Holds t (onlySlot (.body idx)) {t with bodies := write t.bodies idx scope} := by
  refine {(Holds.now t (onlySlot (.body idx))) with bodies := ?_}
  intro i x hit free
  have ne : i.val ≠ idx.val := fun e => free (by rw [UScalar.eq_of_val_eq e])
  change (write t.bodies idx scope).val[i.val]? = some x
  rwa [Arena.untouched _ _ _ _ ne]

theorem putDecl (live : Live w r p m)
    (open' : r (.body zone.body)) (old : Members zone r m.tree ds)
    (room : declaredUnits ds < Usize.max) (node : Saved r m.tree (.declaration x') (.declaration d)) :
    ∃ t, raw.Tree.declare m.tree zone.body x' = .ok t ∧
      Live w r p {m with tree := t} ∧ Apart (.body zone.body) m {m with tree := t} ∧
      Members zone r t (ds++[d]) ∧ bill {m with tree := t} p = bill m p := by
  obtain ⟨v,get,opens,output,b,read⟩ := old.located
  have space : v.declarations.val.length < Usize.max := by
    rw [declsCount read.read];exact (declaredCount _).trans_lt room
  let next := {v with declarations := Arena.snoc v.declarations x' space}
  let u := {m.tree with bodies := write m.tree.bodies zone.body next}
  have away : Holds m.tree (onlySlot (.body zone.body)) u := heldBody _ _ _
  have held : Holds m.tree r u :=
    (Holds.now _ _).keep (by rintro k _ eq;change k = .body zone.body at eq;subst k;exact open') away
  refine ⟨u,Arena.declare get x' space,?_,⟨away,fun _ _ h => h,fun _ _ h => h⟩,
    ⟨next,Arena.written get next,opens,output,b,?_⟩,?_⟩
  · apply live.transport held (Preserves.refl _ _) rfl
    intro k hit
    have old := live.ownedSlots k hit
    cases k <;> first | exact old | simpa [u,existsAt,write_val] using old
  · intro y hold
    dsimp only [next]
    rw [Arena.list]
    exact decls_snoc (read.after held hold) (node.after held hold)
  simp [u,bill,write_val]

end

/-! Effects on sibling slots and older scopes when a frame returns. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {gs : List Group} {ids : List raw.Group} {names : ByName}
  {m q : Parser} {mask : Mask} {ds : List Syntax.Declaration} {zone : Zone} {items : Items}

variable {os es : List Term} {d : Syntax.Declaration} {x' : raw.Declaration}

theorem HeldAt {k : Slot} (held : Holds t (onlySlot k) u) (may : r k) :
    Holds t r u :=
  (Holds.now _ _).keep (by rintro x _ eq;change x = k at eq;subst x;exact may) held

theorem PendingGroups.retain (h : PendingGroups s r m ids gs) (hold : Holds m.tree r q.tree)
    (safe : Preserves r m.tree mask)
    (rawAt : ∀ i ∈ ids, ∀ x, m.tree.groups.val[i.val]? = some x → q.tree.groups.val[i.val]? = some x)
    (privateAt : ∀ i ∈ ids, ∀ x, m.declarations.families.val[i.val]? = some x →
      q.declarations.families.val[i.val]? = some x) :
    PendingGroups s mask q ids gs := by
  apply transformPairs h
  intro i mem g _ stored
  obtain ⟨cs,f,loc,at',ok⟩ := stored
  exact ⟨cs,f,rawAt i mem _ loc,privateAt i mem _ at',ok.weaken hold safe⟩

theorem PendingGroups.grow (h : PendingGroups s r m ids gs) (big : Base m q)
    (safe : Preserves r m.tree mask) : PendingGroups s mask q ids gs :=
  h.retain (supports big.toExtends _) safe (fun _ _ _ a => big.groups a)
    (fun _ _ _ a => big.families a)

theorem Work.grow (h : Work w zone m ids gs os es ds) (big : Base m q) :
    Work w zone q ids gs os es ds :=
  ⟨h.toBase.trans big,h.toLinesAt.grow big.toExtends,h.fresh,h.distinct,
    h.pending.grow big (Preserves.refl _ _)⟩

theorem State.grow (h : State w zone m items ids names) (big : Base m q) :
    State w zone q items ids names := by
  obtain ⟨st,get,order,reg⟩ := h.activeTable
  exact ⟨h.toWork.grow big,h.aligned,st,big.tables get,order,reg⟩

theorem Work.add (h : Work w zone m ids gs os es ds)
    (live : Live w (zone.activeMask ids) p m) (room : declaredUnits ds < Usize.max)
    (read : Saved (zone.activeMask ids) m.tree (.declaration x') (.declaration d)) :
    ∃ t, raw.Tree.declare m.tree zone.body x' = .ok t ∧
      Live w (zone.activeMask ids) p {m with tree := t} ∧
      Work w zone {m with tree := t} ids gs os es (ds++[d]) ∧
      bill {m with tree := t} p = bill m p := by
  have open' : zone.activeMask ids (.body zone.body) := .inr (.inl rfl)
  obtain ⟨t,run,ok,apart,placed,cost⟩ := putDecl live open' h.members room read
  have keep := HeldAt apart.toHolds open'
  refine ⟨t,run,ok,⟨apart.restore h.toBase ?_,⟨placed,?_,?_⟩,h.fresh,h.distinct,?_⟩,cost⟩
  · simp [existsAt,Zone.body,Arena.index]
  · exact h.opened.weaken keep (Preserves.refl _ _) (fun _ g => apart.bundles g (by simp [onlySlot]))
  · exact h.written.weaken keep (Preserves.refl _ _) (fun _ g => apart.bundles g (by simp [onlySlot]))
  exact h.pending.retain keep (Preserves.refl _ _)
    (fun _ _ _ g => apart.groups g (by simp [onlySlot])) (fun _ _ _ h => h)

end

/-! Closing one family releases only its own slot. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group}
  {m q : Parser} {ds : List Syntax.Declaration} {zone : Zone}

variable {os es : List Term}

theorem Filed.away (h : Filed w r m q idx g p) : Apart (.group idx) m q :=
  ⟨h.held,by rw [h.decls];exact fun _ _ x => x,by rw [h.decls];exact fun _ _ x => x⟩

theorem Work.retire (h : Work w zone m (idx::ids) (g::gs) os es ds)
    (out : Filed w (zone.activeMask ids) m q idx g p) :
    Work w zone q ids gs os es ds := by
  have keep := HeldAt out.held (zone.inScope (List.mem_cons_self (a := idx) (l := ids)))
  have later : Preserves (zone.activeMask (idx::ids)) m.tree (zone.activeMask ids) := by
    rw [Zone.remove];exact Preserves.closing _ _ _
  have lt := h.fresh idx List.mem_cons_self
  obtain ⟨absent,distinct⟩ := List.nodup_cons.mp h.distinct
  have original := h.pending
  cases original with
  | cons _ rest =>
    refine ⟨out.away.restore h.toBase (by simp [existsAt];exact lt),
      h.toLinesAt.weaken keep later
        (fun _ x => out.held.bodies x (by simp [onlySlot]))
        (fun _ x => out.held.bundles x (by simp [onlySlot]))
        (fun _ x => out.held.bundles x (by simp [onlySlot])),
      fun _ ok => h.fresh _ (List.mem_cons_of_mem _ ok),distinct,?_⟩
    refine PendingGroups.retain rest keep later ?_ (fun _ _ _ a => out.away.families a)
    intro i mem x at'
    apply out.held.groups at'
    intro same
    have e : i = idx := Slot.group.inj same
    exact absent (e ▸ mem)

theorem Work.finalizeOne (h : Work w zone m (idx::ids) (g::gs) os es ds)
    (live : Live w (zone.activeMask (idx::ids)) p m) (room : Space w p (6*g.arms.length)) :
    ∃ q, Filed w (zone.activeMask ids) m q idx g p ∧ Work w zone q ids gs os es ds := by
  have first : Joined w.s (zone.activeMask (idx::ids)) m idx g := by
    cases h.pending with | cons a _ => exact a
  obtain ⟨q,file⟩ := finalize live (zone.inScope List.mem_cons_self)
    (zone.retire (h.fresh idx List.mem_cons_self) (List.nodup_cons.mp h.distinct).1)
    (by rw [Zone.remove];exact fun _ k => .inl k) first room
  exact ⟨q,file,h.retire file⟩

end

/-! The completion cursor follows the stored first-occurrence order. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

variable {g : Group} {idx : Usize} {ids : List raw.Group} {m q y : Parser} {zone : Zone}
  {items : Items} {xs : List Action}

variable {d : Syntax.Declaration}

variable {st : Table} {k : Usize}

open parser.declarations

theorem tableGet {d : Declarations} (get : d.tables.val[idx.val]? = some st) :
    Declarations.table d idx = .ok st := by simp [Declarations.table,readAt,get]

theorem nextGroup {d : Declarations} (get : d.tables.val[zone.table.val]? = some st)
    (tail : st.order.val.drop k.val = idx::ids) (items : Items) :
    Declarations.ordered d (zone.frame items) k = .ok idx ∧
      k < alloc.vec.Vec.len st.order ∧ st.order.val.drop (Layout.inc k).val = ids := by
  have pos : st.order.val[k.val]? = some idx := by
    have := congrArg (fun xs => xs[0]?) tail
    simpa [List.getElem?_drop] using this
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  refine ⟨?_,lt,?_⟩
  · simp [Declarations.ordered,Zone.frame,tableGet get,readAt,pos]
  rw [Layout.inc_val k (lt.trans_le st.order.property),←List.drop_drop,tail];rfl

def finishing (m : Parser) (zone : Zone) (items : Items) (st : Table) (k : Usize)
    (stack : Stack) :=
  Parser.complete_groups_loop m.input m.tree m.numbers m.declarations stack m.result
    zone.body zone.table zone.kind items.seen items.opened (alloc.vec.Vec.len st.order) k

def doneWith (m : Parser) (stack : Stack) :=
  (m.input,m.tree,m.numbers,m.declarations,stack,m.result)

theorem finishEarlier (get : m.declarations.tables.val[zone.table.val]? = some st)
    (order : st.order.val.drop k.val = idx::ids)
    (items : Items) (file : Filed w r m q idx g p)
    (store : raw.Tree.declare q.tree zone.body (.Clauses idx) = .ok t)
    (run : ∀ stack, finishing {q with tree := t} zone items st (Layout.inc k) stack =
      .ok (doneWith y stack)) :
    ∀ stack, finishing m zone items st k stack = .ok (doneWith y stack) := by
  obtain ⟨branch,lt,_⟩ := nextGroup get order items
  intro stack
  unfold Zone.frame at branch
  rw [finishing,Parser.complete_groups_loop,ite_eq_left lt,branch,bind_ok]
  simp [file.run stack,store,lift]
  exact run stack

end

end RustM3.Driver
