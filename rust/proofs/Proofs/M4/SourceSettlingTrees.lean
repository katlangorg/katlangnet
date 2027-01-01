import Proofs.M4.SourceSettlingWeight
import Proofs.M4.SourceScheduledRewriting

/-! Detection replaces every recorded expression by a finished copy. Old tables
only grow, so a copy stays finished, and it costs no more than the price of the
loaded expression. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledRewriting (Grown place_edit)
open SourceScheduledResolution (Whole)
open SourceScheduledSettlement (Tall iter_runs finishes)
open Access.Root (appended)

variable {b g h c : graph.Graph} {m u v : overlay.Map} {s : scope.Scopes}
  {n o : graph.Node} {k j : Nat} {f : «structure».Facts}

/-- Tables that a detection reads only grow. -/
structure Grows (g h : graph.Graph) : Prop where
  nodes : g.nodes.val <+: h.nodes.val
  rows : g.rows.val <+: h.rows.val
  links : g.links.val <+: h.links.val
  names : h.names = g.names
  bodies : h.bodies.val.length = g.bodies.val.length

theorem Grows.refl (g : graph.Graph) : Grows g g :=
  ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩

theorem Grows.trans (one : Grows g h) (two : Grows h c) : Grows g c :=
  ⟨one.nodes.trans two.nodes,one.rows.trans two.rows,one.links.trans two.links,
    two.names.trans one.names,two.bodies.trans one.bodies⟩

private theorem before {α} {xs ys : List α} (grow : xs <+: ys) {i : Nat} {x}
    (read : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨zs,eq⟩ := grow
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem Grows.parts (grow : Grows g h) {t : graph.Term} {es} (parts : children g t = some es) :
    children h t = some es := by
  cases t with
  | Capture r | List r | Call _ r | Select _ r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp parts
    exact Option.map_eq_some_iff.mpr ⟨v,before grow.rows read,rfl⟩
  | Dot n m x o k =>
    cases o with
    | none => exact parts
    | some r =>
      obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp parts
      exact Option.map_eq_some_iff.mpr ⟨v,before grow.rows read,rfl⟩
  | Comparison n k =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp parts
    exact Option.map_eq_some_iff.mpr ⟨v,before grow.links read,rfl⟩
  | _ => exact parts

private theorem grown_more (t : Grown b s g k n) (le : k ≤ j) : Grown b s g j n := by
  cases t with
  | intro read parts old names member block below size =>
    exact .intro read parts old names member block below (size.trans le)

private theorem grown_later (t : Grown b s g k n) (grow : Grows g h) : Grown b s h k n := by
  induction t with
  | intro read parts old names member block _ size ih =>
    exact .intro (before grow.nodes read) (grow.parts parts) old
      (fun i eq => by rw [grow.names]; exact names i eq)
      (fun m i x o c eq => by rw [grow.names]; exact member m i x o c eq)
      (fun i eq => by rw [grow.bodies]; exact block i eq) ih size

private noncomputable def least (b : graph.Graph) (s : scope.Scopes) (g : graph.Graph)
    (n : graph.Node) : Nat := sInf {k | Grown b s g k n}

/-- A finished copy from the weights of its parts in order. -/
private theorem grown_of {e : graph.Expression} {es : List Address} {ws : List Nat}
    (read : g.nodes.val[n.val]? = some e) (parts : children g e.term = some es)
    (old : n.val < b.nodes.val.length → Placed s n)
    (names : ∀ i, e.term = .Read i ∨ e.term = .Parameter i → i.val < g.names.words.val.length)
    (member : ∀ m i x o c, e.term = .Dot m i x o c → i.val < g.names.words.val.length)
    (block : ∀ i, e.term = .Block i → i.val < g.bodies.val.length)
    (below : List.Forall₂ (fun (k : Nat) (y : Address) => Grown b s g k y.1) ws es)
    (size : 1 + ws.sum ≤ k) : Grown b s g k n := by
  have each : (∀ y ∈ es, Grown b s g (least b s g y.1) y.1) ∧
      (es.map fun y => least b s g y.1).sum ≤ ws.sum := by
    clear parts size
    induction below with
    | nil => exact ⟨by simp,le_rfl⟩
    | @cons k y ws es one _ ih =>
      have found : Grown b s g (least b s g y.1) y.1 :=
        Nat.sInf_mem (s := {k | Grown b s g k y.1}) ⟨k,one⟩
      have less : least b s g y.1 ≤ k := Nat.sInf_le one
      refine ⟨fun z hit => ?_,?_⟩
      · rcases List.mem_cons.mp hit with rfl | hit
        · exact found
        exact ih.1 z hit
      simp only [List.map_cons,List.sum_cons]
      have := ih.2
      omega
  exact .intro (w := fun y => least b s g y.1) read parts old names member block each.1
    (by have := each.2; omega)

/-- The current copy of an expression. -/
private def Out (m : overlay.Map) (x z : graph.Node) : Prop :=
  ∃ p, m.places.val[x.val]? = some p ∧ z = p.rewritten

/-- Old places keep their copies. -/
private def Kept (m u : overlay.Map) : Prop := ∀ (i : Nat) p, m.places.val[i]? = some p →
  ∃ q, u.places.val[i]? = some q ∧ q.rewritten = p.rewritten ∧ q.detected = p.detected

private theorem Kept.refl (m : overlay.Map) : Kept m m := fun _ p read => ⟨p,read,rfl,rfl⟩

private theorem Kept.trans (one : Kept m u) (two : Kept u v) : Kept m v := by
  intro i p read
  obtain ⟨q,read,a,b⟩ := one i p read
  obtain ⟨r,read,c,d⟩ := two i q read
  exact ⟨r,read,c.trans a,d.trans b⟩

private theorem output_of {z} (run : overlay.Map.output m n = .ok z) : Out m n z := by
  unfold overlay.Map.output overlay.Map.at at run
  obtain ⟨p,at_,run⟩ := returned run
  cases Result.ok_injective run
  simp only [fetch,deref_val,bind_ok] at at_
  cases read : m.places.val[n.val]? with
  | none =>
    rw [read] at at_
    simp at at_
  | some q =>
    rw [read] at at_
    cases Result.ok_injective at_
    exact ⟨p,read,rfl⟩

private theorem associated {i : graph.Node} {x} (run : overlay.Map.associate m i x = .ok u) :
    i.val = m.places.val.length ∧ u.places.val.length = m.places.val.length + 1 ∧ Kept m u := by
  unfold overlay.Map.associate at run
  obtain ⟨_,check,run⟩ := returned run
  obtain ⟨ps,push,run⟩ := returned run
  cases Result.ok_injective run
  have eq := appended push
  have same : i = alloc.vec.Vec.len m.places := by
    unfold massert at check
    split at check
    · next h => exact UScalar.eq_of_val_eq (by simpa using h)
    simp at check
  refine ⟨by rw [same]; simp,by change ps.val.length = _; rw [eq]; simp,fun j p read => ?_⟩
  exact ⟨p,by
    change ps.val[j]? = _
    rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read,rfl,rfl⟩

private theorem stamped {i : graph.Node} {r x} (run : overlay.Map.stamp m i r x = .ok u) :
    u.places.val.length = m.places.val.length ∧ Kept m u := by
  unfold overlay.Map.stamp at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit] at run
  cases read : m.places.val[i.val]? with
  | none =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    refine ⟨by simp [RustM3.Slots.untouched],?_⟩
    simp only [RustM3.Slots.untouched]
    exact .refl m
  | some p =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    have value : ∀ q : overlay.Place,
        (RustM3.write m.places i q).val = m.places.val.set i.val q := RustM3.write_val _ _
    refine ⟨?_,fun j q at_ => ?_⟩
    · change (RustM3.write m.places i {p with route := r, fallback := x}).val.length = _
      rw [value,List.length_set]
    change ∃ z, (RustM3.write m.places i {p with route := r, fallback := x}).val[j]? = some z ∧ _
    rw [value]
    by_cases same : i.val = j
    · subst same
      cases Option.some.inj (read.symm.trans at_)
      exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,rfl,rfl⟩
    exact ⟨q,by rw [List.getElem?_set_ne same]; exact at_,rfl,rfl⟩

private theorem grafted {t} (run : overlay.Map.from m g n t = .ok (o,u,h)) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ o.val = g.nodes.val.length ∧
      h.nodes.val = g.nodes.val ++ [{e with term := t}] ∧ Grows g h ∧ h.patterns = g.patterns ∧
        u.places.val.length = h.nodes.val.length ∧ Kept m u := by
  unfold overlay.Map.from at run
  obtain ⟨e,read,run⟩ := returned run
  obtain ⟨ns,push,run⟩ := returned run
  obtain ⟨p,_,run⟩ := returned run
  obtain ⟨u1,assoc,run⟩ := returned run
  obtain ⟨u2,stamp,run⟩ := returned run
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  have nodes := appended push
  obtain ⟨at_,more,one⟩ := associated assoc
  obtain ⟨same,two⟩ := stamped stamp
  refine ⟨e,(Admit.expr_iff ..).mp read,by simp,nodes,⟨⟨_,nodes.symm⟩,List.prefix_refl _,
    List.prefix_refl _,rfl,rfl⟩,rfl,?_,one.trans two⟩
  change u2.places.val.length = ns.val.length
  rw [same,more,nodes,← at_]
  simp

private theorem bundled_loop : ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
    (changed : Bool) (list : alloc.vec.Vec graph.Node) r, Rest it xs →
    overlay.Map.bundle_loop it m changed list = .ok r →
      ∃ ys, r.2.val = list.val ++ ys ∧ List.Forall₂ (Out m) xs ys ∧
        (r.1 = false → changed = false ∧ ys = xs) := by
  intro xs
  induction xs with
  | nil =>
    intro it changed list r pending run
    rw [overlay.Map.bundle_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],by simp,.nil,fun h => ⟨h,rfl⟩⟩
  | cons z zs ih =>
    intro it changed list r pending run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.bundle_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,out,run⟩ := returned run
    obtain ⟨d,flag,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    obtain ⟨ys,value,pairs,same⟩ := ih next d w r later run
    refine ⟨o :: ys,by rw [value,appended push]; simp,.cons (output_of out) pairs,fun quiet => ?_⟩
    obtain ⟨still,rfl⟩ := same quiet
    subst still
    split at flag
    · simp at flag
    next ne =>
      cases Result.ok_injective flag
      exact ⟨rfl,by rw [show o = z from UScalar.eq_of_val_eq (by simpa using ne)]⟩

private theorem bundled {r q} (run : overlay.Map.bundle m g r = .ok (q,h)) :
    ∃ v w, g.rows.val[r.val]? = some v ∧ h.rows.val[q.val]? = some w ∧
      List.Forall₂ (Out m) v.val w.val ∧ Grows g h ∧ h.nodes = g.nodes ∧
        h.patterns = g.patterns := by
  unfold overlay.Map.bundle graph.Graph.bundle_items at run
  obtain ⟨items,found,run⟩ := returned run
  simp only [fetch,deref_val,bind_ok] at found
  cases read : g.rows.val[r.val]? with
  | none =>
    rw [read] at found
    simp at found
  | some v =>
    rw [read] at found
    dsimp only at found
    cases Result.ok_injective found
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨it',again,pending⟩ := finishes (iter_runs v)
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨⟨c,list⟩,loop,run⟩ := returned run
    obtain ⟨ys,value,pairs,same⟩ := bundled_loop v.val it false _ _ pending loop
    have value : list.val = ys := by simpa using value
    simp only [uncurry_apply_pair] at run
    split at run
    · unfold graph.Graph.bundle at run
      obtain ⟨rs,push,run⟩ := returned run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have rows := appended push
      exact ⟨v,list,rfl,by simp [rows],value ▸ pairs,⟨List.prefix_refl _,⟨[list],rows.symm⟩,
        List.prefix_refl _,rfl,rfl⟩,rfl,rfl⟩
    next quiet =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨_,rfl⟩ := same (by simpa using quiet)
      exact ⟨v,v,rfl,read,pairs,.refl _,rfl,rfl⟩

private theorem compared_loop : ∀ (xs : List graph.Link) (it : core.slice.iter.Iter graph.Link)
    (changed : Bool) (list : alloc.vec.Vec graph.Link) r, Rest it xs →
    overlay.Map.comparison_loop it m changed list = .ok r →
      ∃ ys, r.2.val = list.val ++ ys ∧
        List.Forall₂ (fun x y : graph.Link => Out m x.operand y.operand) xs ys ∧
        (r.1 = false → changed = false ∧ ys = xs) := by
  intro xs
  induction xs with
  | nil =>
    intro it changed list r pending run
    rw [overlay.Map.comparison_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],by simp,.nil,fun h => ⟨h,rfl⟩⟩
  | cons z zs ih =>
    intro it changed list r pending run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.comparison_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,out,run⟩ := returned run
    obtain ⟨d,flag,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    obtain ⟨ys,value,pairs,same⟩ := ih next d w r later run
    refine ⟨{z with operand := o} :: ys,by rw [value,appended push]; simp,
      .cons (output_of out) pairs,fun quiet => ?_⟩
    obtain ⟨still,rfl⟩ := same quiet
    subst still
    split at flag
    · simp at flag
    next ne =>
      cases Result.ok_injective flag
      exact ⟨rfl,by rw [show o = z.operand from UScalar.eq_of_val_eq (by simpa using ne)]⟩

private theorem compared {r q} {v : alloc.vec.Vec graph.Link} (read : g.links.val[r.val]? = some v)
    (run : overlay.Map.comparison m g r = .ok (q,h)) : ∃ w, h.links.val[q.val]? = some w ∧
      List.Forall₂ (fun x y : graph.Link => Out m x.operand y.operand) v.val w.val ∧ Grows g h ∧
        h.nodes = g.nodes ∧ h.patterns = g.patterns := by
  unfold overlay.Map.comparison at run
  simp only [fetch,deref_val,bind_ok,read] at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs v)
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨⟨c,list⟩,loop,run⟩ := returned run
  obtain ⟨ys,value,pairs,same⟩ := compared_loop v.val it false _ _ pending loop
  have value : list.val = ys := by simpa using value
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨rs,push,run⟩ := returned run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have rows := appended push
    exact ⟨list,by simp [rows],value ▸ pairs,⟨List.prefix_refl _,List.prefix_refl _,
      ⟨[list],rows.symm⟩,rfl,rfl⟩,rfl,rfl⟩
  next quiet =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨_,rfl⟩ := same (by simpa using quiet)
    exact ⟨v,read,pairs,.refl _,rfl,rfl⟩

/-- Every recorded expression has a finished copy. -/
structure Fit (b : graph.Graph) (s : scope.Scopes) (m : overlay.Map) (g : graph.Graph) : Prop where
  grow : Grows b g
  size : m.places.val.length = g.nodes.val.length
  trees : ∀ n, Placed s n → ∃ p, m.places.val[n.val]? = some p ∧ p.rewritten = p.detected ∧
    ∀ k, Paid b k n → Grown b s g k p.detected

private theorem Fit.later (fit : Fit b s m g) (grow : Grows g h)
    (size : u.places.val.length = h.nodes.val.length) (kept : Kept m u) : Fit b s u h := by
  refine ⟨fit.grow.trans grow,size,fun n here => ?_⟩
  obtain ⟨p,read,same,tree⟩ := fit.trees n here
  obtain ⟨q,now,one,two⟩ := kept _ _ read
  refine ⟨q,now,by rw [one,two,same],fun k paid => ?_⟩
  rw [two]
  exact grown_later (tree k paid) grow

private theorem Fit.out (fit : Fit b s m g) {x z} (here : Placed s x) (out : Out m x z)
    (paid : Paid b k x) : Grown b s g k z := by
  obtain ⟨p,read,same,tree⟩ := fit.trees x here
  obtain ⟨q,again,rfl⟩ := out
  cases Option.some.inj (read.symm.trans again)
  rw [same]
  exact tree k paid

private theorem Fit.outs {β} (fit : Fit b s m g) (grow : Grows g h) (p : β → graph.Node)
    {w : Address → Nat} {es : List Address} {ds : List β} (all : ∀ x ∈ es, Placed s x.1)
    (below : ∀ x ∈ es, Paid b (w x) x.1)
    (pairs : List.Forall₂ (fun x y => Out m x.1 (p y)) es ds) :
    List.Forall₂ (fun (k : Nat) y => Grown b s h k (p y)) (es.map w) ds := by
  induction pairs with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons (grown_later (fit.out (all _ List.mem_cons_self) one (below _ List.mem_cons_self))
        grow)
      (ih (fun x hit => all x (List.mem_cons_of_mem _ hit))
        fun x hit => below x (List.mem_cons_of_mem _ hit))

/-- What one detection step leaves behind. -/
private structure Next (b : graph.Graph) (s : scope.Scopes) (m : overlay.Map) (g : graph.Graph)
    (n o : graph.Node) (u : overlay.Map) (h : graph.Graph) : Prop where
  grow : Grows g h
  lists : h.patterns = g.patterns
  size : u.places.val.length = h.nodes.val.length
  kept : Kept m u
  tree : ∀ k, Paid b k n → Grown b s h k o

private theorem cost_pos (t : graph.Term) : 1 ≤ cost t := by
  cases t <;> simp [cost]

private theorem tagged_pairs {R : graph.Node → graph.Node → Prop} {p} {xs ys : List graph.Node}
    (pairs : List.Forall₂ R xs ys) : List.Forall₂ (fun x y : Address => R x.1 y.1)
      (xs.map (tagged p)) (ys.map (tagged p)) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr pairs)

private theorem argued_right {α} {R : α → graph.Node → Prop} {xs : List α} {ys : List graph.Node}
    (pairs : List.Forall₂ R xs ys) :
    List.Forall₂ (fun x (y : Address) => R x y.1) xs (arguments ys) := by
  have all : ∀ i, List.Forall₂ (fun x (y : Address) => R x y.1) xs
      ((ys.zipIdx i).map fun x => (x.1,.inl x.2)) := by
    induction pairs with
    | nil => intro i; exact .nil
    | cons one _ ih => intro i; exact .cons one (ih (i+1))
  exact all 0

private theorem argued_left {β} {R : graph.Node → β → Prop} {xs : List graph.Node} {ys : List β}
    (pairs : List.Forall₂ R xs ys) :
    List.Forall₂ (fun (x : Address) y => R x.1 y) (arguments xs) ys := by
  have all : ∀ i, List.Forall₂ (fun (x : Address) y => R x.1 y)
      ((xs.zipIdx i).map fun x => (x.1,.inl x.2)) ys := by
    induction pairs with
    | nil => intro i; exact .nil
    | cons one _ ih => intro i; exact .cons one (ih (i+1))
  exact all 0

/-- A copy with the current copies of the parts. -/
private theorem rebuilt {t : graph.Term} {e es ds} (fit : Fit b s m g) (row : Grows g c)
    (same : c.nodes = g.nodes) (lists : c.patterns = g.patterns)
    (read : b.nodes.val[n.val]? = some e) (parts : children b e.term = some es)
    (all : ∀ x ∈ es, Placed s x.1) (run : overlay.Map.from m c n t = .ok (o,u,h))
    (new : children c t = some ds)
    (pairs : List.Forall₂ (fun x y : Address => Out m x.1 y.1) es ds)
    (names : ∀ i, t = .Read i ∨ t = .Parameter i → i.val < b.names.words.val.length)
    (member : ∀ m i x o c, t = .Dot m i x o c → i.val < b.names.words.val.length)
    (block : ∀ i, t = .Block i → i.val < b.bodies.val.length) : Next b s m g n o u h := by
  obtain ⟨d,_,place,nodes,grow,keep,size,kept⟩ := grafted run
  have whole := (fit.grow.trans row).trans grow
  refine ⟨row.trans grow,keep.trans lists,size,kept,fun k paid => ?_⟩
  cases paid with
  | intro read' parts' below room =>
    cases Option.some.inj (read.symm.trans read')
    cases Option.some.inj (parts.symm.trans parts')
    refine grown_of (e := {d with term := t}) (by rw [nodes,place]; simp) (grow.parts new)
      (fun low => ?_) (fun i eq => by rw [whole.names]; exact names i eq)
      (fun m i x o c eq => by rw [whole.names]; exact member m i x o c eq)
      (fun i eq => by rw [whole.bodies]; exact block i eq)
      (fit.outs (row.trans grow) (fun y : Address => y.1) all below pairs)
      (by have := cost_pos e.term; omega)
    have := fit.grow.nodes.length_le
    rw [place,same] at low
    omega

/-- The expression itself stays in use. -/
private theorem remained {e} (fit : Fit b s m g) (here : Placed s n)
    (read : b.nodes.val[n.val]? = some e) (leaf : children b e.term = some [])
    (names : ∀ i, e.term = .Read i ∨ e.term = .Parameter i → i.val < b.names.words.val.length)
    (member : ∀ m i x o c, e.term = .Dot m i x o c → i.val < b.names.words.val.length)
    (block : ∀ i, e.term = .Block i → i.val < b.bodies.val.length) : Next b s m g n n m g := by
  refine ⟨.refl g,rfl,fit.size,.refl m,fun k paid => ?_⟩
  cases paid with
  | intro read' parts' below room =>
    cases Option.some.inj (read.symm.trans read')
    cases Option.some.inj (leaf.symm.trans parts')
    exact grown_of (ws := []) (before fit.grow.nodes read) (fit.grow.parts leaf) (fun _ => here)
      (fun i eq => by rw [fit.grow.names]; exact names i eq)
      (fun m i x o c eq => by rw [fit.grow.names]; exact member m i x o c eq)
      (fun i eq => by rw [fit.grow.bodies]; exact block i eq) .nil
      (by have := cost_pos e.term; simp only [List.sum_nil]; omega)

private theorem copied (fit : Fit b s m g) (here : Placed s n) (whole : Whole b n)
    (all : ∀ e es, b.nodes.val[n.val]? = some e → children b e.term = some es →
      ∀ x ∈ es, Placed s x.1)
    (run : overlay.Map.children m g n = .ok (o,u,h)) : Next b s m g n o u h := by
  cases whole.written with
  | @intro _ _ e read _ _ member names block =>
    obtain ⟨es,parts⟩ := whole.parts read
    have all := all e es read parts
    unfold overlay.Map.children at run
    rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok] at run
    cases form : e.term with
    | Number | Text | Boolean | Empty | Read | Parameter | Hole | Block =>
      rw [form] at run
      dsimp only at run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact remained fit here read (by rw [form]; rfl) names member block
    | Grace inner left right =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      cases Option.some.inj parts
      refine ⟨.refl g,rfl,fit.size,.refl m,fun k paid => ?_⟩
      cases paid with
      | intro read' parts' below room =>
        cases Option.some.inj (read.symm.trans read')
        rw [form] at parts' room
        cases Option.some.inj parts'
        have mem : tagged .Grace inner ∈ [tagged .Grace inner] := List.mem_singleton_self _
        refine grown_more (fit.out (all _ mem) (output_of out) (below _ mem)) ?_
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at room
        omega
    | Capture r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow same lists read (by rw [form]; exact parts) all run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩) (tagged_pairs pairs) (by simp) (by simp) (by simp)
    | List r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow same lists read (by rw [form]; exact parts) all run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩) (tagged_pairs pairs) (by simp) (by simp) (by simp)
    | Call x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow same lists read (by rw [form]; exact parts) all run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons (output_of out) (argued_left (argued_right pairs))) (by simp) (by simp) (by simp)
    | Select x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow same lists read (by rw [form]; exact parts) all run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons (output_of out) (tagged_pairs pairs)) (by simp) (by simp) (by simp)
    | Comparison x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨w,new,pairs,grow,same,lists⟩ := compared (before fit.grow.links old) row
      exact rebuilt fit grow same lists read (by rw [form]; exact parts) all run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons (output_of out) (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
            pairs)))
        (by simp) (by simp) (by simp)
    | Spread x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt fit (.refl g) rfl rfl read (by rw [form]; rfl) all run rfl
        (.cons (output_of out) .nil) (by simp) (by simp) (by simp)
    | Unary op x =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt fit (.refl g) rfl rfl read (by rw [form]; rfl) all run rfl
        (.cons (output_of out) .nil) (by simp) (by simp) (by simp)
    | Binary op x y =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨z',out',run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt fit (.refl g) rfl rfl read (by rw [form]; rfl) all run rfl
        (.cons (output_of out) (.cons (output_of out') .nil)) (by simp) (by simp) (by simp)
    | Dot x word site args fall =>
      have bound : ∀ m i x' o c y a d, graph.Term.Dot y word site a d = .Dot m i x' o c →
          i.val < b.names.words.val.length := by
        intro m i x' o c y a d eq
        cases eq
        exact member _ _ _ _ _ form
      rw [form] at run parts
      dsimp only at run
      cases args with
      | none =>
        dsimp only at run
        rw [bind_ok] at run
        simp only [uncurry_apply_pair] at run
        obtain ⟨z,out,run⟩ := returned run
        obtain ⟨z',out',run⟩ := returned run
        cases Option.some.inj parts
        exact rebuilt fit (.refl g) rfl rfl read (by rw [form]; rfl) all run rfl
          (.cons (output_of out) (.cons (output_of out') .nil)) (by simp)
          (fun m i x' o c eq => bound m i x' o c _ _ _ eq) (by simp)
      | some r =>
        dsimp only at run
        obtain ⟨⟨c,slots⟩,pick,run⟩ := returned run
        obtain ⟨⟨q,c'⟩,row,pick⟩ := returned pick
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
        simp only [uncurry_apply_pair] at run
        obtain ⟨z,out,run⟩ := returned run
        obtain ⟨z',out',run⟩ := returned run
        obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
        obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
        cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
        exact rebuilt fit grow same lists read (by rw [form]; exact parts) all run
          (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
          (.cons (output_of out) (.cons (output_of out') (argued_left (argued_right pairs))))
          (by simp) (fun m i x' o c eq => bound m i x' o c _ _ _ eq) (by simp)

private theorem spread_of {r : graph.Node} {l} (run : overlay.Map.spread m g r l = .ok (o,u,h)) :
    o.val = g.nodes.val.length ∧ (∃ x y, h.nodes.val = g.nodes.val ++ [⟨.Spread r none,x,y⟩]) ∧
      Grows g h ∧ h.patterns = g.patterns ∧ u.places.val.length = h.nodes.val.length ∧ Kept m u :=
          by
  unfold overlay.Map.spread graph.Graph.expression at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨z,c⟩,make,run⟩ := returned run
  obtain ⟨ns,push,made⟩ := returned make
  clear make
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective made)
  simp only [uncurry_apply_pair] at run
  obtain ⟨u1,assoc,run⟩ := returned run
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  have nodes := appended push
  obtain ⟨at_,more,one⟩ := associated assoc
  refine ⟨by simp,⟨_,_,nodes⟩,⟨⟨_,nodes.symm⟩,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩,rfl,
    ?_,one⟩
  change u1.places.val.length = ns.val.length
  rw [more,nodes,← at_]
  simp

private theorem lowered_loop_of : ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
    (list : alloc.vec.Vec graph.Node) r, Rest it xs →
    overlay.Map.lowered_loop it m list = .ok r →
      ∃ ys, r.val = list.val ++ ys ∧ List.Forall₂ (Out m) xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro it list r pending run
    rw [overlay.Map.lowered_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],by simp,.nil⟩
  | cons z zs ih =>
    intro it list r pending run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.lowered_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,out,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    obtain ⟨ys,value,pairs⟩ := ih next w r later run
    exact ⟨o :: ys,by rw [value,appended push]; simp,.cons (output_of out) pairs⟩

/-- A call of the fallback in place of a dot. The receiver enters as a spread argument. -/
private theorem lowered_of {e recv word site args fall l} (fit : Fit b s m g)
    (read : b.nodes.val[n.val]? = some e) (form : e.term = .Dot recv word site args fall)
    {es} (parts : children b e.term = some es) (all : ∀ x ∈ es, Placed s x.1)
    (run : overlay.Map.lowered m g n l recv fall args = .ok (o,u,h)) : Next b s m g n o u h := by
  unfold overlay.Map.lowered at run
  obtain ⟨callee,calleeOut,run⟩ := returned run
  obtain ⟨target,targetOut,run⟩ := returned run
  obtain ⟨⟨z,u1,g1⟩,spread,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨slots,push,run⟩ := returned run
  have slots' : slots.val = [z] := by rw [appended push]; simp
  obtain ⟨place,⟨x1,x2,nodes⟩,grow,lists,size,kept⟩ := spread_of spread
  have next := fit.later grow size kept
  have finish : ∀ (list : alloc.vec.Vec graph.Node) (xs ys : List graph.Node),
      list.val = z :: ys → List.Forall₂ (Out u1) xs ys →
      es = tagged .Receiver recv :: tagged .Fallback fall :: arguments xs → (do
        let (a,c) ← graph.Graph.bundle g1 list
        overlay.Map.from u1 c n (.Call callee a)) = .ok (o,u,h) → Next b s m g n o u h := by
    intro list xs ys value pairs shape run
    obtain ⟨⟨a,c⟩,row,run⟩ := returned run
    unfold graph.Graph.bundle at row
    obtain ⟨rs,put,row⟩ := returned row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective row)
    have rows := appended put
    obtain ⟨d,_,at_,more,grow2,lists2,size2,kept2⟩ := grafted run
    have mid : Grows g1 {g1 with rows := rs} :=
      ⟨List.prefix_refl _,⟨[list],rows.symm⟩,List.prefix_refl _,rfl,rfl⟩
    have tail := mid.trans grow2
    refine ⟨grow.trans tail,lists2.trans lists,size2,kept.trans kept2,fun k paid => ?_⟩
    cases paid with
    | @intro _ _ es' w _ read' parts' below room =>
      cases Option.some.inj (read.symm.trans read')
      cases Option.some.inj (parts.symm.trans parts')
      rw [form] at room
      have short := fit.grow.nodes.length_le
      have wide := grow.nodes.length_le
      subst shape
      simp only [List.map_cons,List.sum_cons,cost] at room
      have first : Grown b s h (w (tagged .Fallback fall)) callee :=
        grown_later (fit.out (all _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (output_of calleeOut) (below _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (grow.trans tail)
      have second : Grown b s h (w (tagged .Receiver recv)) target :=
        grown_later (fit.out (all _ List.mem_cons_self) (output_of targetOut)
          (below _ List.mem_cons_self)) (grow.trans tail)
      have mine : h.nodes.val[z.val]? = some ⟨.Spread target none,x1,x2⟩ :=
        before tail.nodes (by rw [nodes,place]; simp)
      have third : Grown b s h (1 + w (tagged .Receiver recv)) z :=
        grown_of (ws := [w (tagged .Receiver recv)]) mine rfl (fun low => by omega)
          (by simp) (by simp) (by simp) (.cons second .nil) (by simp)
      have rest := next.outs tail (fun y : graph.Node => y)
        (fun x hit => all x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit)))
        (fun x hit => below x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit)))
        (argued_left pairs)
      have row : h.rows.val[(alloc.vec.Vec.len g1.rows).val]? = some list :=
        before grow2.rows (by change rs.val[_]? = _; rw [rows]; simp)
      refine grown_of (e := {d with term := .Call callee (alloc.vec.Vec.len g1.rows)})
        (ws := w (tagged .Fallback fall) :: (1 + w (tagged .Receiver recv)) ::
          (arguments xs).map w) (by rw [more,at_]; simp)
        (Option.map_eq_some_iff.mpr ⟨list,row,rfl⟩) (fun low => ?_) (by simp) (by simp) (by simp)
        (.cons first ?_) (by simp only [List.sum_cons]; omega)
      · rw [at_] at low
        change g1.nodes.val.length < _ at low
        omega
      rw [value]
      exact argued_right (.cons third rest)
  rw [form] at parts
  cases args with
  | none =>
    cases Option.some.inj parts
    exact finish slots [] [] slots' .nil rfl run
  | some r =>
    obtain ⟨v,old,shape⟩ := Option.map_eq_some_iff.mp parts
    dsimp only at run
    unfold graph.Graph.bundle_items at run
    simp only [fetch,deref_val,bind_ok,before next.grow.rows old] at run
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨it',again,pending⟩ := finishes (iter_runs v)
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨list,loop,run⟩ := returned run
    obtain ⟨ys,value,pairs⟩ := lowered_loop_of v.val it slots _ pending loop
    exact finish list v.val ys (by rw [value,slots']; rfl) pairs shape.symm run

private theorem Next.stamp {i : graph.Node} {r x} (done : Next b s m g n o u h)
    (run : overlay.Map.stamp u i r x = .ok v) : Next b s m g n o v h := by
  obtain ⟨size,kept⟩ := stamped run
  exact ⟨done.grow,done.lists,size.trans done.size,done.kept.trans kept,done.tree⟩

private theorem edged {e recv word site args fall} (fit : Fit b s m g) (here : Placed s n)
    (whole : Whole b n) (read : b.nodes.val[n.val]? = some e)
    (form : e.term = .Dot recv word site args fall)
    (all : ∀ e es, b.nodes.val[n.val]? = some e → children b e.term = some es →
      ∀ x ∈ es, Placed s x.1)
    (run : overlay.Map.detect_edge m g f s n = .ok (o,u,h)) : Next b s m g n o u h := by
  unfold overlay.Map.detect_edge at run
  rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok,form] at run
  dsimp only at run
  obtain ⟨sel,_,run⟩ := returned run
  obtain ⟨es,parts⟩ := whole.parts read
  cases way : sel.lowered with
  | some l =>
    rw [way] at run
    exact lowered_of fit read form parts (all e es read parts) run
  | none =>
    rw [way] at run
    dsimp only at run
    obtain ⟨⟨z,u1,g1⟩,copy,run⟩ := returned run
    have done := copied fit here whole all copy
    simp only [uncurry_apply_pair] at run
    obtain ⟨w,_,run⟩ := returned run
    cases w with
    | none =>
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact done
    | some w =>
      dsimp only at run
      split at run
      · obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
        exact done
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      obtain ⟨u2,stamp,run⟩ := returned run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact done.stamp stamp

/-- One recorded expression is replaced by a finished copy. -/
private theorem detected (fit : Fit b s m g) (here : Placed s n) (whole : Whole b n)
    (all : ∀ e es, b.nodes.val[n.val]? = some e → children b e.term = some es →
      ∀ x ∈ es, Placed s x.1)
    (run : overlay.Map.detector m g f s n = .ok (o,u,h)) : Next b s m g n o u h := by
  have copy : overlay.Map.children m g n = .ok (o,u,h) → Next b s m g n o u h :=
    copied fit here whole all
  cases whole.written with
  | @intro _ _ e read _ _ member names block =>
    unfold overlay.Map.detector at run
    rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok] at run
    cases form : e.term with
    | Dot => exact edged fit here whole read form all (by rw [form] at run; exact run)
    | Read word =>
      have bound : overlay.Map.from m g n (.Parameter word) = .ok (o,u,h) →
          Next b s m g n o u h := fun run =>
        rebuilt fit (.refl g) rfl rfl read (by rw [form]; rfl) (by simp) run rfl .nil
          (fun i eq => by
            rcases eq with eq | eq <;> cases eq
            exact names _ (.inl form)) (by simp) (by simp)
      rw [form] at run
      dsimp only at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          split at run
          · exact bound run
          exact copy run
        exact bound run
      exact copy run
    | _ =>
      rw [form] at run
      exact copy run

private theorem replaced {z} (run : overlay.Map.replace m n z = .ok u) :
    ∃ p, m.places.val[n.val]? = some p ∧
      u.places.val = m.places.val.set n.val {p with rewritten := z} := by
  unfold overlay.Map.replace at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit] at run
  cases read : m.places.val[n.val]? with
  | none =>
    rw [read] at run
    simp at run
  | some p =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    exact ⟨p,rfl,RustM3.write_val m.places n {p with rewritten := z}⟩

/-- The new copy of an expression becomes its current one. -/
private theorem Fit.settle (fit : Fit b s m g) (done : Next b s m g n o u h) {q : overlay.Place}
    (low : n.val < u.places.val.length) (write : v.places.val = u.places.val.set n.val q)
    (one : q.rewritten = o) (two : q.detected = o) : Fit b s v h := by
  have next := fit.later done.grow done.size done.kept
  refine ⟨next.grow,by rw [write,List.length_set]; exact next.size,fun x here => ?_⟩
  by_cases same : n = x
  · subst same
    exact ⟨q,by rw [write,List.getElem?_set_self low],one.trans two.symm,
      fun k paid => by rw [two]; exact done.tree k paid⟩
  obtain ⟨p,read,rest⟩ := next.trees x here
  exact ⟨p,by rw [write,List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq)]; exact read,
    rest⟩

/-- What the walk over the levels may use of every recorded expression. -/
structure Ready (b : graph.Graph) (s : scope.Scopes) : Prop where
  whole : ∀ n, Placed s n → Whole b n
  parts : ∀ n e es, Placed s n → b.nodes.val[n.val]? = some e → children b e.term = some es →
    ∀ x ∈ es, Placed s x.1

private theorem occurrences_of (ready : Ready b s) (vs : alloc.vec.Vec graph.Node)
    (used : ∀ n ∈ vs.val, Placed s n) : ∀ (i : Nat) (w : Usize) m g r, w.val = i → Fit b s m g →
      overlay.Map.level_loop0 m g f s vs w = .ok r →
        Fit b s r.1 r.2 ∧ Grows g r.2 ∧ r.2.patterns = g.patterns := by
  intro i
  induction i with
  | zero =>
    intro w m g r zero fit run
    rw [overlay.Map.level_loop0.eq_def,ite_eq_right (by scalar_tac)] at run
    cases Result.ok_injective run
    exact ⟨fit,.refl g,rfl⟩
  | succ i ih =>
    intro w m g r size fit run
    rw [overlay.Map.level_loop0.eq_def,ite_eq_left (by scalar_tac)] at run
    have less : (core.num.Usize.saturating_sub w 1#usize).val = i := by
      rw [RustM3.sub_val]
      simp [size]
    simp only [lift,bind_ok,fetch,deref_val] at run
    cases read : vs.val[(core.num.Usize.saturating_sub w 1#usize).val]? with
    | none =>
      rw [read] at run
      exact ih _ m g r less fit run
    | some n =>
      rw [read] at run
      dsimp only at run
      have here := used n (List.mem_of_getElem? read)
      obtain ⟨⟨new,u,g1⟩,step,run⟩ := returned run
      have done := detected fit here (ready.whole n here) (fun e es => ready.parts n e es here) step
      simp only [uncurry_apply_pair] at run
      obtain ⟨o,_,run⟩ := returned run
      obtain ⟨⟨m2,z⟩,pick,last⟩ := returned run
      have same : m2.places = u.places ∧ z = new := by
        cases o with
        | none =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
          exact ⟨rfl,rfl⟩
        | some o =>
          obtain ⟨⟨_,_⟩,_,pick⟩ := returned pick
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
          exact ⟨rfl,rfl⟩
      obtain ⟨places,rfl⟩ := same
      simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit,places] at last
      obtain ⟨p,old,_⟩ := fit.trees n here
      obtain ⟨q,now,_⟩ := done.kept _ _ old
      rw [now] at last
      simp only [bind_ok] at last
      obtain ⟨u2,put,last⟩ := returned last
      obtain ⟨q',at_,write⟩ := replaced put
      have low := (List.getElem?_eq_some_iff.mp now).choose
      change (RustM3.write u.places n {q with detected := z}).val[n.val]? = some q' at at_
      change u2.places.val = (RustM3.write u.places n {q with detected := z}).val.set n.val _ at write
      rw [RustM3.write_val,List.getElem?_set_self low] at at_
      cases Option.some.inj at_
      rw [RustM3.write_val,List.set_set] at write
      obtain ⟨one,two,three⟩ := ih _ u2 g1 r less
        (fit.settle done low write rfl rfl) last
      exact ⟨one,done.grow.trans two,three.trans done.lists⟩

private theorem edited {i : graph.Instance} {a back} (run : graph.Graph.edit g i = .ok (a,back)) :
    back = Lowering.put g i := by
  cases read : g.bodies.val[i.val]? with
  | none =>
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,changeAt,read] at run
  | some c =>
    exact (Prod.mk.inj (Result.ok_injective ((Lowering.edit read).symm.trans run))).2.symm

private theorem Grows.put (i : graph.Instance) (a : graph.Algorithm) :
    Grows g (Lowering.put g i a) :=
  ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,by
    change (RustM3.write g.bodies i a).val.length = _
    rw [RustM3.write_val,List.length_set]⟩

private theorem published {id : graph.Instance} (run : overlay.Map.publish m g id = .ok h) :
    Grows g h ∧ h.nodes = g.nodes ∧ h.patterns = g.patterns := by
  unfold overlay.Map.publish at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨r,g1⟩,one,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨q,g2⟩,two,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨a1,back⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨_,_,_,_,_,grow,same,lists⟩ := bundled one
  obtain ⟨_,_,_,_,_,grow2,same2,lists2⟩ := bundled two
  rw [edited edit]
  exact ⟨(grow.trans grow2).trans (.put _ _),same2.trans same,lists2.trans lists⟩

private theorem holders_of {id : graph.Instance} : ∀ (zs : List scope.Row)
    (it : core.slice.iter.Iter scope.Row) (g : graph.Graph) (prev : graph.Instance) r, Rest it zs →
      overlay.Map.level_loop1 it m g id prev = .ok r →
        Grows g r.1 ∧ r.1.nodes = g.nodes ∧ r.1.patterns = g.patterns ∧ r.2 = id := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev r pending run
    rw [overlay.Map.level_loop1.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl g,rfl,rfl,rfl⟩
  | cons z zs ih =>
    intro it g prev r pending run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.level_loop1.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · obtain ⟨g1,publish,run⟩ := returned run
        obtain ⟨grow,same,lists⟩ := published publish
        obtain ⟨one,two,three,four⟩ := ih next g1 _ r later run
        exact ⟨grow.trans one,two.trans same,three.trans lists,four⟩
      exact ih next g _ r later run
    exact ih next g _ r later run

private theorem inputs_of {id : graph.Instance} : ∀ (zs : List «structure».Input)
    (it : core.slice.iter.Iter «structure».Input) (list : alloc.vec.Vec graph.Pattern) r,
      Rest it zs → overlay.Map.level_loop2 it s id list = .ok r →
        r.val.length ≤ list.val.length + zs.length := by
  intro zs
  induction zs with
  | nil =>
    intro it list r pending run
    rw [overlay.Map.level_loop2.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    simp
  | cons z zs ih =>
    intro it list r pending run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.level_loop2.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,_,run⟩ := returned run
    rw [List.length_cons]
    cases o with
    | none =>
      have := ih next list r later run
      omega
    | some o =>
      dsimp only at run
      obtain ⟨w,push,run⟩ := returned run
      have := ih next w r later run
      rw [appended push,List.length_append,List.length_singleton] at this
      omega

open Access.Root in
private theorem signed (i : graph.Patterns) : ∀ (v : alloc.vec.Vec graph.Pattern) (j : Usize),
    Returns (fun w => w.val.length = v.val.length) (graph.Graph.signature_loop v i j) := by
  apply graph.Graph.signature_loop.fixpoint_induct i
    (motive := fun loop => ∀ v j, Returns (fun w => w.val.length = v.val.length) (loop v j))
  · frame_admissible
  intro loop ih v j w run
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice graph.Pattern)
      v.slice j = .ok (v.val[j.val]?,v.slice.set_opt j) := RustM3.update _ _
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,write] at run
  cases read : v.val[j.val]? with
  | none =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    simp [RustM3.Slots.untouched]
  | some p =>
    rw [read] at run
    dsimp only at run
    have next : ∀ q, (RustM3.write v j q).val.length = v.val.length := by
      intro q
      rw [RustM3.write_val,List.length_set]
    obtain ⟨t,_,run⟩ := returned run
    exact (ih (RustM3.write v j {p with kind := t}) _ w run).trans (next _)

/-- How many inputs one body infers. -/
def inferred (f : «structure».Facts) (i : graph.Instance) : Nat :=
  match f.summaries.val[i.val]? with
  | some x => x.inputs.val.length
  | none => 0

/-- New parameter lists, one at most for each inferred input. -/
private def Lists (f : «structure».Facts) (ids : List graph.Instance) (g h : graph.Graph) : Prop :=
  ∃ news, h.patterns.val = g.patterns.val ++ news ∧
    (news.map fun v => v.val.length).sum ≤ (ids.map (inferred f)).sum

private theorem level_of (ready : Ready b s) {id : graph.Instance} {r} (fit : Fit b s m g)
    (run : overlay.Map.level m g f s id = .ok r) :
    Fit b s r.1 r.2 ∧ Lists f [id] g r.2 := by
  unfold overlay.Map.level at run
  obtain ⟨l,at_,run⟩ := returned run
  have read := (SourceScheduledTables.level_iff _).mp at_
  obtain ⟨⟨u,g1⟩,first,run⟩ := returned run
  obtain ⟨fit1,grow1,lists1⟩ := occurrences_of ready l.occurrences
    (fun n hit => ⟨l,List.mem_of_getElem? read,hit⟩) _ _ m g _ rfl fit first
  simp only [uncurry_apply_pair] at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs l.written)
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨⟨g2,id'⟩,second,last⟩ := returned run
  obtain ⟨grow2,same2,lists2,eq⟩ := holders_of l.written.val it g1 id _ pending second
  dsimp only at eq
  subst eq
  obtain ⟨g3,third,last⟩ := returned last
  obtain ⟨grow3,same3,lists3⟩ := published third
  have nodes : g3.nodes = g1.nodes := same3.trans same2
  have lists : g3.patterns = g.patterns := lists3.trans (lists2.trans lists1)
  have fit3 : Fit b s u g3 := fit1.later (grow2.trans grow3) (by rw [nodes]; exact fit1.size) (.refl
      u)
  obtain ⟨x,found,last⟩ := returned last
  obtain ⟨e,_,last⟩ := returned last
  split at last
  · cases Result.ok_injective last
    exact ⟨fit3,[],by rw [lists]; simp,by simp⟩
  obtain ⟨it2,start2,last⟩ := returned last
  obtain ⟨it2',again2,pending2⟩ := finishes (iter_runs x.inputs)
  cases Result.ok_injective (again2.symm.trans start2)
  obtain ⟨list,build,last⟩ := returned last
  have short := inputs_of x.inputs.val it2 _ _ pending2 build
  obtain ⟨⟨new,g4⟩,sign,last⟩ := returned last
  unfold graph.Graph.signature at sign
  obtain ⟨back,loop,sign⟩ := returned sign
  obtain ⟨ps,push,sign⟩ := returned sign
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective sign)
  obtain ⟨⟨a,put⟩,edit,last⟩ := returned last
  cases Result.ok_injective last
  rw [edited edit]
  have grow4 : Grows g3 {g3 with patterns := ps} :=
    ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩
  have size := signed _ list 0#usize back loop
  refine ⟨fit3.later (grow4.trans (.put _ _)) fit3.size (.refl u),[back],?_,?_⟩
  · change ps.val = _
    rw [appended push,lists]
  have known : f.summaries.val[id'.val]? = some x := by
    unfold «structure».Facts.summary at found
    simp only [fetch,deref_val,bind_ok] at found
    cases hit : f.summaries.val[id'.val]? with
    | none =>
      rw [hit] at found
      simp at found
    | some y =>
      rw [hit] at found
      cases Result.ok_injective found
      rfl
  have got : inferred f id' = x.inputs.val.length := by
    unfold inferred
    rw [known]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,got,size]
  simpa using short

private theorem levels_of (ready : Ready b s) : ∀ (ids : List graph.Instance)
    (it : core.slice.iter.Iter graph.Instance) (m : overlay.Map) (g : graph.Graph) r, Rest it ids →
      Fit b s m g →
      overlay.Map.detect_loop it m g f s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads = .ok r →
        Fit b s r.1 r.2 ∧ Lists f ids g r.2 := by
  intro ids
  induction ids with
  | nil =>
    intro it m g r pending fit run
    rw [overlay.Map.detect_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨fit,[],by simp,by simp⟩
  | cons id ids ih =>
    intro it m g r pending fit run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.detect_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨u,h⟩,level,run⟩ := returned run
    obtain ⟨fit1,xs,one,two⟩ := level_of ready fit level
    obtain ⟨fit2,ys,three,four⟩ := ih next u h r later fit1 run
    refine ⟨fit2,xs ++ ys,by rw [three,one,List.append_assoc],?_⟩
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil] at two ⊢
    omega

/-- A loaded tree is its own copy. -/
private theorem loaded (ready : Ready b s) (paid : Paid b k n) (here : Placed s n) :
    Grown b s b k n := by
  induction paid with
  | @intro n e es w k read parts _ size ih =>
    cases (ready.whole n here).written with
    | intro read' _ _ member names block =>
      cases Option.some.inj (read.symm.trans read')
      exact .intro read parts (fun _ => here) names member block
        (fun x hit => ih x hit (ready.parts n e es here read parts x hit))
        (by have := cost_pos e.term; omega)

/-- A detection from fresh places leaves a finished copy for every recorded expression, and one
list of inferred names at most for each listed body. -/
theorem detection_fits (ready : Ready b s) {old : overlay.Map} {x}
    (blank : overlay.Map.empty = .ok old) (extend : overlay.Map.extend old b = .ok x)
    (run : overlay.Map.detect x b f s = .ok (m,g)) : Fit b s m g ∧
      ∃ news, g.patterns.val = b.patterns.val ++ news ∧
        (news.map fun v => v.val.length).sum ≤ (s.order.val.map (inferred f)).sum := by
  obtain ⟨_,again,place⟩ := _root_.RustM4.Configured.fresh_map b blank
  cases Result.ok_injective (extend.symm.trans again)
  have none : old.places.val = [] := by
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    cases Result.ok_injective blank
    rfl
  have start : Fit b s x b := by
    refine ⟨.refl b,place.size,fun n here => ?_⟩
    cases ready.whole n here with
    | intro read _ _ _ =>
      exact ⟨_,place.fresh n (by simp [none]) (List.getElem?_eq_some_iff.mp read).choose,rfl,
        fun k paid => loaded ready paid here⟩
  unfold overlay.Map.detect at run
  obtain ⟨it,begun,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs s.order)
  cases Result.ok_injective (again.symm.trans begun)
  exact levels_of ready s.order.val it x b _ pending start run

end RustM4.Configured.SourceSettling
