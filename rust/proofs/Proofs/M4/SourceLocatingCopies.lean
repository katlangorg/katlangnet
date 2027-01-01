import Proofs.M4.SourceSettlingTrees
import Proofs.M4.SourceScheduledChecksRefused

/-! The detection copies every recorded expression. A copy has at most twice as many levels as
its source, and everything below it comes from the parts of the source. An open expression is
followed further: its copy is final, so that publishing a body again changes none of its open
rows. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledRewriting (place_edit)
open SourceScheduledResolution (Whole)
open SourceScheduledSettlement (iter_runs finishes)
open SourceSettling (Placed Grows Ready)
open SourceScheduledChecks (Deep)
open Access.Root (appended)

/-- A tree with at most `d` levels. The written sources of its places lie in `Q`. -/
inductive Drawn (m : overlay.Map) (g : graph.Graph) (Q : graph.Node → Prop) :
    Nat → graph.Node → Prop
  | intro {d : Nat} {n : graph.Node} {e : graph.Expression} {xs : List Address}
      {p : overlay.Place} (read : g.nodes.val[n.val]? = some e)
      (parts : children g e.term = some xs) (place : m.places.val[n.val]? = some p)
      (known : ∀ q, p.origin = .Written q → Q q)
      (next : ∀ x ∈ xs, Drawn m g Q d x.1) : Drawn m g Q (d+1) n

variable {b g h c : graph.Graph} {m u v : overlay.Map} {s : scope.Scopes}
  {n o : graph.Node} {k j d D : Nat} {f : «structure».Facts} {Q T : graph.Node → Prop}

/-- Old places keep their source and their copies. -/
def Steady (m u : overlay.Map) : Prop := ∀ (i : Nat) p, m.places.val[i]? = some p →
  ∃ q, u.places.val[i]? = some q ∧ q.rewritten = p.rewritten ∧ q.detected = p.detected ∧
    q.origin = p.origin

theorem Steady.refl (m : overlay.Map) : Steady m m := fun _ p read => ⟨p,read,rfl,rfl,rfl⟩

theorem Steady.trans (one : Steady m u) (two : Steady u v) : Steady m v := by
  intro i p read
  obtain ⟨q,read,a,b,c⟩ := one i p read
  obtain ⟨r,read,a',b',c'⟩ := two i q read
  exact ⟨r,read,a'.trans a,b'.trans b,c'.trans c⟩

/-- An entry of a table stays in its place while the table grows. -/
theorem before {α} {xs ys : List α} (grow : xs <+: ys) {i : Nat} {x}
    (read : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨zs,eq⟩ := grow
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

/-- Old places keep their source. -/
def Origins (m u : overlay.Map) : Prop := ∀ (i : Nat) p, m.places.val[i]? = some p →
  ∃ q, u.places.val[i]? = some q ∧ q.origin = p.origin

/-- A map with the same copies has the same origins. -/
theorem Steady.origins (kept : Steady m u) : Origins m u := fun i p read =>
  let ⟨q,now,_,_,same⟩ := kept i p read
  ⟨q,now,same⟩

/-- A copy stays one while the program and its places grow. -/
theorem Drawn.later (tree : Drawn m g Q d n) (kept : Origins m u) (grow : Grows g h) :
    Drawn u h Q d n := by
  induction tree with
  | intro read parts place known _ ih =>
    obtain ⟨q,now,same⟩ := kept _ _ place
    exact .intro (before grow.nodes read) (grow.parts parts) now (same ▸ known) ih

private theorem Drawn.weaken (tree : Drawn m g Q d n) : ∀ {l : Nat}, d ≤ l → Drawn m g Q l n := by
  induction tree with
  | intro read parts place known _ ih =>
    intro l le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_right_comm]
    exact .intro read parts place known fun x hit => ih x hit (Nat.le_add_right _ _)

/-- A copy is as shallow as its bound says. -/
theorem Drawn.deep (tree : Drawn m g Q d n) : Deep g d n := by
  induction tree with
  | intro read parts _ _ _ ih => exact .intro read parts ih

/-- A set of recorded expressions that contains the parts of its members. -/
structure Closed (b : graph.Graph) (s : scope.Scopes) (Q : graph.Node → Prop) : Prop where
  inside : ∀ n, Q n → Placed s n
  parts : ∀ n e es, Q n → b.nodes.val[n.val]? = some e → children b e.term = some es →
    ∀ x ∈ es, Q x.1

/-- The open expressions of the ordered bodies with the operands of their graces. -/
structure Aims (b : graph.Graph) (s : scope.Scopes) (T : graph.Node → Prop) (D : Nat) : Prop where
  inside : ∀ n, T n → Placed s n
  deep : ∀ n, T n → ∃ d, 2 * d ≤ D ∧ Deep b d n
  grace : ∀ n e c l r, T n → b.nodes.val[n.val]? = some e → e.term = .Grace c l r → T c

/-- An entry of an open row. A loaded one is an open expression. A new one is its own copy. -/
def Top (b : graph.Graph) (s : scope.Scopes) (T : graph.Node → Prop) (D : Nat) (m : overlay.Map)
    (g : graph.Graph) (z : graph.Node) : Prop :=
  ∃ p, m.places.val[z.val]? = some p ∧ (∃ q, p.origin = .Written q ∧ T q) ∧
    Drawn m g (Placed s) D z ∧ (T z ∨ b.nodes.val.length ≤ z.val ∧ p.rewritten = z)

/-- A final entry stays final while the program grows and the map keeps its copies. -/
theorem Top.later {z : graph.Node} (top : Top b s T D m g z) (kept : Steady m u)
    (grow : Grows g h) : Top b s T D u h z := by
  obtain ⟨p,read,⟨q,origin,mem⟩,tree,way⟩ := top
  obtain ⟨p',now,one,_,three⟩ := kept _ _ read
  exact ⟨p',now,⟨q,three.trans origin,mem⟩,tree.later kept.origins grow,
    way.imp_right fun ⟨low,same⟩ => ⟨low,one.trans same⟩⟩

/-- The current copy of an expression. -/
def Out (m : overlay.Map) (x z : graph.Node) : Prop :=
  ∃ p, m.places.val[x.val]? = some p ∧ z = p.rewritten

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

/-- A new place is its own copy and has the given origin. -/
theorem associated {i : graph.Node} {x} (run : overlay.Map.associate m i x = .ok u) :
    i.val = m.places.val.length ∧ u.places.val.length = m.places.val.length + 1 ∧ Steady m u ∧
      ∃ p, u.places.val[i.val]? = some p ∧ p.rewritten = i ∧ p.detected = i ∧ p.origin = x := by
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
  have place : i.val = m.places.val.length := by rw [same]; simp
  refine ⟨place,by change ps.val.length = _; rw [eq]; simp,fun j p read => ?_,_,by
    change ps.val[i.val]? = _
    rw [eq,place,List.getElem?_concat_length],rfl,rfl,rfl⟩
  exact ⟨p,by
    change ps.val[j]? = _
    rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read,rfl,rfl,rfl⟩

/-- A stamp changes no copy and no origin. -/
theorem stamped {i : graph.Node} {r x} (run : overlay.Map.stamp m i r x = .ok u) :
    u.places.val.length = m.places.val.length ∧ Steady m u := by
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
      exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,rfl,rfl,rfl⟩
    exact ⟨q,by rw [List.getElem?_set_ne same]; exact at_,rfl,rfl,rfl⟩

private theorem place_of {p} (run : overlay.Map.at m n = .ok p) :
    m.places.val[n.val]? = some p := by
  unfold overlay.Map.at at run
  simp only [fetch,deref_val,bind_ok] at run
  cases read : m.places.val[n.val]? with
  | none =>
    rw [read] at run
    simp at run
  | some q =>
    rw [read] at run
    cases Result.ok_injective run
    rfl

/-- A new expression in place of `n`. It is its own copy and has the source of `n`. -/
private theorem grafted {t} (run : overlay.Map.from m g n t = .ok (o,u,h)) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ o.val = g.nodes.val.length ∧
      h.nodes.val = g.nodes.val ++ [{e with term := t}] ∧ Grows g h ∧ h.bodies = g.bodies ∧
        u.places.val.length = h.nodes.val.length ∧ Steady m u ∧
          ∃ p q, m.places.val[n.val]? = some p ∧ u.places.val[o.val]? = some q ∧
            q.rewritten = o ∧ q.origin = p.origin := by
  unfold overlay.Map.from at run
  obtain ⟨e,read,run⟩ := returned run
  obtain ⟨ns,push,run⟩ := returned run
  obtain ⟨p,here,run⟩ := returned run
  obtain ⟨u1,assoc,run⟩ := returned run
  obtain ⟨u2,stamp,run⟩ := returned run
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  have nodes := appended push
  obtain ⟨at_,more,one,q,place,a,_,b⟩ := associated assoc
  obtain ⟨same,two⟩ := stamped stamp
  obtain ⟨q',place',a',_,b'⟩ := two _ _ place
  refine ⟨e,(Admit.expr_iff ..).mp read,by simp,nodes,⟨⟨_,nodes.symm⟩,List.prefix_refl _,
    List.prefix_refl _,rfl,rfl⟩,rfl,?_,one.trans two,p,q',place_of here,place',a'.trans a,
      b'.trans b⟩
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
        h.bodies = g.bodies := by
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
        h.nodes = g.nodes ∧ h.bodies = g.bodies := by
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

/-- What holds of the places while the levels are visited. -/
structure Hold (b : graph.Graph) (s : scope.Scopes) (T : graph.Node → Prop) (D : Nat)
    (m : overlay.Map) (g : graph.Graph) : Prop where
  grow : Grows b g
  size : m.places.val.length = g.nodes.val.length
  own : ∀ n : graph.Node, n.val < b.nodes.val.length →
    ∃ p, m.places.val[n.val]? = some p ∧ p.origin = .Written n
  same : ∀ n p, Placed s n → m.places.val[n.val]? = some p → p.rewritten = p.detected
  copies : ∀ Q, Closed b s Q → ∀ n z d, Q n → Deep b d n → Out m n z → Drawn m g Q (2*d) z
  tops : ∀ n z, T n → Out m n z → Top b s T D m g z

/-- What one detection step leaves behind. -/
private structure Next (b : graph.Graph) (s : scope.Scopes) (T : graph.Node → Prop) (D : Nat)
    (m : overlay.Map) (g : graph.Graph) (n o : graph.Node) (u : overlay.Map) (h : graph.Graph) :
    Prop where
  grow : Grows g h
  bodies : h.bodies = g.bodies
  size : u.places.val.length = h.nodes.val.length
  kept : Steady m u
  copy : ∀ Q, Closed b s Q → ∀ d, Q n → Deep b d n → Drawn u h Q (2*d) o
  top : T n → Top b s T D u h o

private theorem Hold.outs {β} (fit : Hold b s T D m g) (kept : Steady m u) (grow : Grows g h)
    (closed : Closed b s Q) (p : β → graph.Node) {es : List Address} {ds : List β}
    (all : ∀ x ∈ es, Q x.1) (deep : ∀ x ∈ es, Deep b d x.1)
    (pairs : List.Forall₂ (fun x y => Out m x.1 (p y)) es ds) :
    ∀ y ∈ ds, Drawn u h Q (2*d) (p y) := by
  induction pairs with
  | nil => simp
  | cons one _ ih =>
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact (fit.copies Q closed _ _ d (all _ List.mem_cons_self) (deep _ List.mem_cons_self)
        one).later kept.origins grow
    exact ih (fun x hit => all x (List.mem_cons_of_mem _ hit))
      (fun x hit => deep x (List.mem_cons_of_mem _ hit)) y hit

private theorem spread_of {r : graph.Node} {l} (run : overlay.Map.spread m g r l = .ok (o,u,h)) :
    o.val = g.nodes.val.length ∧ (∃ x y, h.nodes.val = g.nodes.val ++ [⟨.Spread r none,x,y⟩]) ∧
      Grows g h ∧ h.bodies = g.bodies ∧ u.places.val.length = h.nodes.val.length ∧ Steady m u ∧
        ∃ p, u.places.val[o.val]? = some p ∧ ∀ q, p.origin ≠ .Written q := by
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
  obtain ⟨at_,more,one,p,place,_,_,source⟩ := associated assoc
  refine ⟨by simp,⟨_,_,nodes⟩,⟨⟨_,nodes.symm⟩,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩,rfl,
    ?_,one,p,place,fun q eq => by rw [source] at eq; cases eq⟩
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

private theorem Closed.placed (ready : Ready b s) : Closed b s (Placed s) :=
  ⟨fun _ here => here,ready.parts⟩

/-- A new top of the trees of all sets. -/
private theorem topped (ready : Ready b s) (aims : Aims b s T D) {p} (here : T n)
    (place : u.places.val[o.val]? = some p) (source : p.origin = .Written n)
    (way : T o ∨ b.nodes.val.length ≤ o.val ∧ p.rewritten = o)
    (copy : ∀ Q, Closed b s Q → ∀ d, Q n → Deep b d n → Drawn u h Q (2*d) o) :
    Top b s T D u h o := by
  obtain ⟨d,le,deep⟩ := aims.deep n here
  exact ⟨p,place,⟨n,source,here⟩,
    (copy _ (.placed ready) d (aims.inside n here) deep).weaken le,way⟩

/-- A copy with the current copies of the parts. -/
private theorem rebuilt {t : graph.Term} {e es ds} (ready : Ready b s) (aims : Aims b s T D)
    (fit : Hold b s T D m g) (row : Grows g c)
    (same : c.nodes = g.nodes) (flat : c.bodies = g.bodies)
    (read : b.nodes.val[n.val]? = some e) (parts : children b e.term = some es)
    (run : overlay.Map.from m c n t = .ok (o,u,h))
    (new : children c t = some ds)
    (pairs : List.Forall₂ (fun x y : Address => Out m x.1 y.1) es ds) :
    Next b s T D m g n o u h := by
  obtain ⟨x,_,place,nodes,grow,bodies,size,kept,p,q,old,now,self,source⟩ := grafted run
  have low := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨p',old',origin⟩ := fit.own n low
  cases Option.some.inj (old'.symm.trans old)
  have origin := source.trans origin
  have copy : ∀ Q, Closed b s Q → ∀ d, Q n → Deep b d n → Drawn u h Q (2*d) o := by
    intro Q closed d here deep
    obtain ⟨d,rfl,xs,list,below⟩ := deep.parts read
    cases Option.some.inj (parts.symm.trans list)
    refine (Drawn.intro (e := {x with term := t}) (by rw [nodes,place]; simp) (grow.parts new) now
      (fun r eq => ?_) (fit.outs kept (row.trans grow) closed (fun y : Address => y.1)
        (closed.parts n e es here read parts) below pairs)).weaken (by omega)
    rw [origin] at eq
    cases eq
    exact here
  refine ⟨row.trans grow,bodies.trans flat,size,kept,copy,fun here =>
    topped ready aims here now origin (.inr ⟨?_,self⟩) copy⟩
  have := fit.grow.nodes.length_le
  rw [place,same]
  exact this

/-- The expression itself stays in use. -/
private theorem remained {e} (ready : Ready b s) (aims : Aims b s T D) (fit : Hold b s T D m g)
    (read : b.nodes.val[n.val]? = some e) (leaf : children b e.term = some []) :
    Next b s T D m g n n m g := by
  have low := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨p,old,origin⟩ := fit.own n low
  have copy : ∀ Q, Closed b s Q → ∀ d, Q n → Deep b d n → Drawn m g Q (2*d) n := by
    intro Q closed d here deep
    obtain ⟨d,rfl,_⟩ := deep.parts read
    refine (Drawn.intro (d := 0) (before fit.grow.nodes read) (fit.grow.parts leaf) old
      (fun r eq => ?_) (by simp)).weaken (by omega)
    rw [origin] at eq
    cases eq
    exact here
  exact ⟨.refl g,rfl,fit.size,.refl m,copy,fun here =>
    topped ready aims here old origin (.inl here) copy⟩

set_option maxHeartbeats 400000 in
private theorem copied (ready : Ready b s) (aims : Aims b s T D) (fit : Hold b s T D m g)
    (whole : Whole b n) (run : overlay.Map.children m g n = .ok (o,u,h)) :
    Next b s T D m g n o u h := by
  cases whole.written with
  | @intro _ _ e read _ _ _ _ _ =>
    obtain ⟨es,parts⟩ := whole.parts read
    unfold overlay.Map.children at run
    rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok] at run
    cases form : e.term with
    | Number | Text | Boolean | Empty | Read | Parameter | Hole | Block =>
      rw [form] at run
      dsimp only at run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact remained ready aims fit read (by rw [form]; rfl)
    | Grace inner left right =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      cases Option.some.inj parts
      refine ⟨.refl g,rfl,fit.size,.refl m,fun Q closed d here deep => ?_,fun here =>
        fit.tops _ _ (aims.grace n e inner left right here read form) (output_of out)⟩
      obtain ⟨d,rfl,xs,list,below⟩ := deep.parts read
      have list' := list
      rw [form] at list'
      cases Option.some.inj list'
      have mem : tagged .Grace inner ∈ [tagged .Grace inner] := List.mem_singleton_self _
      exact (fit.copies Q closed _ _ d (closed.parts n e _ here read list _ mem) (below _ mem)
        (output_of out)).weaken (by omega)
    | Capture r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt ready aims fit grow same lists read (by rw [form]; exact parts) run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩) (tagged_pairs pairs)
    | List r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt ready aims fit grow same lists read (by rw [form]; exact parts) run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩) (tagged_pairs pairs)
    | Call x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt ready aims fit grow same lists read (by rw [form]; exact parts) run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons (output_of out) (argued_left (argued_right pairs)))
    | Select x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,same,lists⟩ := bundled row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt ready aims fit grow same lists read (by rw [form]; exact parts) run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons (output_of out) (tagged_pairs pairs))
    | Comparison x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨w,new,pairs,grow,same,lists⟩ := compared (before fit.grow.links old) row
      exact rebuilt ready aims fit grow same lists read (by rw [form]; exact parts) run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons (output_of out) (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
            pairs)))
    | Spread x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt ready aims fit (.refl g) rfl rfl read (by rw [form]; rfl) run rfl
        (.cons (output_of out) .nil)
    | Unary op x =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt ready aims fit (.refl g) rfl rfl read (by rw [form]; rfl) run rfl
        (.cons (output_of out) .nil)
    | Binary op x y =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨z',out',run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt ready aims fit (.refl g) rfl rfl read (by rw [form]; rfl) run rfl
        (.cons (output_of out) (.cons (output_of out') .nil))
    | Dot x word site args fall =>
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
        exact rebuilt ready aims fit (.refl g) rfl rfl read (by rw [form]; rfl) run rfl
          (.cons (output_of out) (.cons (output_of out') .nil))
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
        exact rebuilt ready aims fit grow same lists read (by rw [form]; exact parts) run
          (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
          (.cons (output_of out) (.cons (output_of out') (argued_left (argued_right pairs))))

/-- The copies of old places were the same before. -/
private theorem earlier (kept : Steady m u) {xs ys : List graph.Node}
    (old : ∀ x ∈ xs, ∃ p, m.places.val[x.val]? = some p) (pairs : List.Forall₂ (Out u) xs ys) :
    List.Forall₂ (Out m) xs ys := by
  induction pairs with
  | nil => exact .nil
  | cons one _ ih =>
    refine .cons ?_ (ih fun x hit => old x (List.mem_cons_of_mem _ hit))
    obtain ⟨p,read⟩ := old _ List.mem_cons_self
    obtain ⟨q,now,rfl⟩ := one
    obtain ⟨q',now',same,_⟩ := kept _ _ read
    cases Option.some.inj (now.symm.trans now')
    exact ⟨p,read,same⟩

/-- A call of the fallback in place of a dot. The receiver enters as a spread argument. -/
private theorem lowered_of {e recv word site args fall l} (ready : Ready b s)
    (aims : Aims b s T D) (fit : Hold b s T D m g)
    (read : b.nodes.val[n.val]? = some e) (form : e.term = .Dot recv word site args fall)
    {es} (parts : children b e.term = some es)
    (run : overlay.Map.lowered m g n l recv fall args = .ok (o,u,h)) :
    Next b s T D m g n o u h := by
  unfold overlay.Map.lowered at run
  obtain ⟨callee,calleeOut,run⟩ := returned run
  obtain ⟨target,targetOut,run⟩ := returned run
  obtain ⟨⟨z,u1,g1⟩,spread,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨slots,push,run⟩ := returned run
  have slots' : slots.val = [z] := by rw [appended push]; simp
  obtain ⟨place,⟨x1,x2,nodes⟩,grow,flat,size,kept,pz,hereZ,sourceZ⟩ := spread_of spread
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have finish : ∀ (list : alloc.vec.Vec graph.Node) (xs ys : List graph.Node),
      list.val = z :: ys → List.Forall₂ (Out u1) xs ys →
      es = tagged .Receiver recv :: tagged .Fallback fall :: arguments xs → (do
        let (a,c) ← graph.Graph.bundle g1 list
        overlay.Map.from u1 c n (.Call callee a)) = .ok (o,u,h) → Next b s T D m g n o u h := by
    intro list xs ys value pairs shape run
    obtain ⟨⟨a,c⟩,row,run⟩ := returned run
    unfold graph.Graph.bundle at row
    obtain ⟨rs,put,row⟩ := returned row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective row)
    have rows := appended put
    obtain ⟨y0,_,at_,more,grow2,flat2,size2,kept2,p,q,old,now,self,source⟩ := grafted run
    have mid : Grows g1 {g1 with rows := rs} :=
      ⟨List.prefix_refl _,⟨[list],rows.symm⟩,List.prefix_refl _,rfl,rfl⟩
    have tail := mid.trans grow2
    obtain ⟨p0,old0,origin⟩ := fit.own n low
    obtain ⟨p1,old1,_,_,same1⟩ := kept _ _ old0
    cases Option.some.inj (old1.symm.trans old)
    have origin := source.trans (same1.trans origin)
    have all := kept.trans kept2
    have whole := grow.trans tail
    have copy : ∀ Q, Closed b s Q → ∀ d, Q n → Deep b d n → Drawn u h Q (2*d) o := by
      intro Q closed d here deep
      obtain ⟨d,rfl,xs',list',below⟩ := deep.parts read
      cases Option.some.inj (parts.symm.trans list')
      have inside := closed.parts n e es here read parts
      subst shape
      have memF : tagged .Fallback fall ∈
          tagged .Receiver recv :: tagged .Fallback fall :: arguments xs :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have first : Drawn u h Q (2*d) callee :=
        (fit.copies Q closed _ _ d (inside _ memF) (below _ memF) (output_of calleeOut)).later
          all.origins whole
      have second : Drawn u h Q (2*d) target :=
        (fit.copies Q closed _ _ d (inside _ List.mem_cons_self) (below _ List.mem_cons_self)
          (output_of targetOut)).later all.origins whole
      obtain ⟨qz,nowZ,_,_,sameZ⟩ := kept2 _ _ hereZ
      have third : Drawn u h Q (2*d+1) z :=
        .intro (e := ⟨.Spread target none,x1,x2⟩) (xs := [tagged .Expanded target])
          (before tail.nodes (by rw [nodes,place]; simp)) rfl nowZ
          (fun q eq => absurd (sameZ.symm.trans eq) (sourceZ q)) (by
            intro y hit
            cases List.mem_singleton.mp hit
            exact second)
      have pairs := earlier kept (fun x hit => by
        rw [← SourceChoosing.arguments_fst xs] at hit
        obtain ⟨y,inner,rfl⟩ := List.mem_map.mp hit
        obtain ⟨p,read,_⟩ := fit.own y.1
          (below y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inner))).low
        exact ⟨p,read⟩) pairs
      have rest := fit.outs all whole closed (fun y : graph.Node => y)
        (fun x hit => inside x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit)))
        (fun x hit => below x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit)))
        (argued_left pairs)
      have row : h.rows.val[(alloc.vec.Vec.len g1.rows).val]? = some list :=
        before grow2.rows (by change rs.val[_]? = _; rw [rows]; simp)
      refine (Drawn.intro (d := 2*d+1)
        (e := {y0 with term := .Call callee (alloc.vec.Vec.len g1.rows)})
        (xs := tagged .Callee callee :: arguments (z :: ys))
        (by rw [more,at_]; simp) (Option.map_eq_some_iff.mpr ⟨list,row,by rw [value]⟩) now
        (fun r eq => ?_) ?_).weaken (by omega)
      · rw [origin] at eq
        cases eq
        exact here
      · intro y hit
        rcases List.mem_cons.mp hit with rfl | hit
        · exact first.weaken (by omega)
        have hit : y.1 ∈ z :: ys := by
          have := List.mem_map_of_mem (f := Prod.fst) hit
          rwa [SourceChoosing.arguments_fst] at this
        rcases List.mem_cons.mp hit with eq | hit
        · rw [eq]; exact third
        exact (rest _ hit).weaken (by omega)
    refine ⟨whole,flat2.trans flat,size2,all,copy,fun here =>
      topped ready aims here now origin (.inr ⟨?_,self⟩) copy⟩
    have short := fit.grow.nodes.length_le
    have wide := grow.nodes.length_le
    rw [at_]
    change _ ≤ g1.nodes.val.length
    omega
  rw [form] at parts
  cases args with
  | none =>
    cases Option.some.inj parts
    exact finish slots [] [] slots' .nil rfl run
  | some r =>
    obtain ⟨v,old,shape⟩ := Option.map_eq_some_iff.mp parts
    dsimp only at run
    unfold graph.Graph.bundle_items at run
    simp only [fetch,deref_val,bind_ok,before (fit.grow.trans grow).rows old] at run
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨it',again,pending⟩ := finishes (iter_runs v)
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨list,loop,run⟩ := returned run
    obtain ⟨ys,value,pairs⟩ := lowered_loop_of v.val it slots _ pending loop
    exact finish list v.val ys (by rw [value,slots']; rfl) pairs shape.symm run

private theorem Next.stamp {i : graph.Node} {r x} (done : Next b s T D m g n o u h)
    (run : overlay.Map.stamp u i r x = .ok v) : Next b s T D m g n o v h := by
  obtain ⟨size,kept⟩ := stamped run
  have copy : ∀ Q, Closed b s Q → ∀ d, Q n → Deep b d n → Drawn v h Q (2*d) o :=
    fun Q closed d here deep => (done.copy Q closed d here deep).later kept.origins (.refl h)
  exact ⟨done.grow,done.bodies,size.trans done.size,done.kept.trans kept,copy,
    fun here => (done.top here).later kept (.refl h)⟩

private theorem edged {e recv word site args fall} (ready : Ready b s) (aims : Aims b s T D)
    (fit : Hold b s T D m g) (whole : Whole b n) (read : b.nodes.val[n.val]? = some e)
    (form : e.term = .Dot recv word site args fall)
    (run : overlay.Map.detect_edge m g f s n = .ok (o,u,h)) : Next b s T D m g n o u h := by
  unfold overlay.Map.detect_edge at run
  rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok,form] at run
  dsimp only at run
  obtain ⟨sel,_,run⟩ := returned run
  obtain ⟨es,parts⟩ := whole.parts read
  cases way : sel.lowered with
  | some l =>
    rw [way] at run
    exact lowered_of ready aims fit read form parts run
  | none =>
    rw [way] at run
    dsimp only at run
    obtain ⟨⟨z,u1,g1⟩,copy,run⟩ := returned run
    have done := copied ready aims fit whole copy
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
private theorem detected (ready : Ready b s) (aims : Aims b s T D) (fit : Hold b s T D m g)
    (whole : Whole b n) (run : overlay.Map.detector m g f s n = .ok (o,u,h)) :
    Next b s T D m g n o u h := by
  have copy : overlay.Map.children m g n = .ok (o,u,h) → Next b s T D m g n o u h :=
    copied ready aims fit whole
  cases whole.written with
  | @intro _ _ e read _ _ _ _ _ =>
    unfold overlay.Map.detector at run
    rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok] at run
    cases form : e.term with
    | Dot => exact edged ready aims fit whole read form (by rw [form] at run; exact run)
    | Read word =>
      have bound : overlay.Map.from m g n (.Parameter word) = .ok (o,u,h) →
          Next b s T D m g n o u h := fun run =>
        rebuilt ready aims fit (.refl g) rfl rfl read (by rw [form]; rfl) run rfl .nil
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

/-- A replacement changes the last copy of one place. -/
theorem replaced_entry {z} (run : overlay.Map.replace m n z = .ok u) :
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
private theorem Hold.settle (fit : Hold b s T D m g) (done : Next b s T D m g n o u h)
    (here : Placed s n) (inside : ∀ n, T n → Placed s n)
    (low : ∀ n, Placed s n → n.val < b.nodes.val.length) {p q : overlay.Place}
    (read : u.places.val[n.val]? = some p) (write : v.places.val = u.places.val.set n.val q)
    (one : q.rewritten = o) (two : q.detected = o) (three : q.origin = p.origin) :
    Hold b s T D v h ∧ ∀ z, Top b s T D m g z → Top b s T D v h z := by
  have short := (List.getElem?_eq_some_iff.mp read).choose
  have grown := fit.grow.trans done.grow
  have spot : ∀ i : Nat, i ≠ n.val → v.places.val[i]? = u.places.val[i]? := by
    intro i ne
    rw [write,List.getElem?_set_ne (Ne.symm ne)]
  have spot' : v.places.val[n.val]? = some q := by
    rw [write,List.getElem?_set_self short]
  have origins : Origins u v := by
    intro i x old
    by_cases same : i = n.val
    · subst same
      cases Option.some.inj (read.symm.trans old)
      exact ⟨q,spot',three⟩
    exact ⟨x,by rw [spot i same]; exact old,rfl⟩
  have both : Origins m v := fun i x old => by
    obtain ⟨y,now,_,_,a⟩ := done.kept i x old
    obtain ⟨z,now,b⟩ := origins i y now
    exact ⟨z,now,b.trans a⟩
  have tops : ∀ {z}, Top b s T D u h z → Top b s T D v h z := by
    rintro z ⟨x,old,⟨r,origin,mem⟩,tree,way⟩
    by_cases same : z = n
    · subst same
      cases Option.some.inj (read.symm.trans old)
      refine ⟨q,spot',⟨r,three.trans origin,mem⟩,tree.later origins (.refl h),?_⟩
      rcases way with way | ⟨far,_⟩
      · exact .inl way
      have := low z here
      omega
    exact ⟨x,by rw [spot _ fun eq => same (UScalar.eq_of_val_eq eq)]; exact old,⟨r,origin,mem⟩,
      tree.later origins (.refl h),way⟩
  refine ⟨⟨grown,by rw [write,List.length_set]; exact done.size,fun x inner => ?_,
    fun x y placed now => ?_,fun Q closed x z d mem deep out => ?_,fun x z mem out => ?_⟩,
    fun z top => tops (top.later done.kept done.grow)⟩
  · obtain ⟨y,old,origin⟩ := fit.own x inner
    obtain ⟨y',now,same⟩ := both _ _ old
    exact ⟨y',now,same.trans origin⟩
  · by_cases same : x = n
    · subst same
      cases Option.some.inj (spot'.symm.trans now)
      exact one.trans two.symm
    rw [spot _ fun eq => same (UScalar.eq_of_val_eq eq)] at now
    obtain ⟨y0,old⟩ : ∃ y0, m.places.val[x.val]? = some y0 := by
      obtain ⟨y0,old,_⟩ := fit.own x (low x placed)
      exact ⟨y0,old⟩
    obtain ⟨y1,now',a,b,_⟩ := done.kept _ _ old
    cases Option.some.inj (now.symm.trans now')
    rw [a,b]
    exact fit.same x y0 placed old
  · obtain ⟨y,now,rfl⟩ := out
    by_cases same : x = n
    · subst same
      cases Option.some.inj (spot'.symm.trans now)
      rw [one]
      exact (done.copy Q closed d mem deep).later origins (.refl h)
    rw [spot _ fun eq => same (UScalar.eq_of_val_eq eq)] at now
    obtain ⟨y0,old,_⟩ := fit.own x (low x (closed.inside x mem))
    obtain ⟨y1,now',a,_,_⟩ := done.kept _ _ old
    cases Option.some.inj (now.symm.trans now')
    rw [a]
    exact (fit.copies Q closed x _ d mem deep ⟨y0,old,rfl⟩).later both done.grow
  · obtain ⟨y,now,rfl⟩ := out
    by_cases same : x = n
    · subst same
      cases Option.some.inj (spot'.symm.trans now)
      rw [one]
      exact tops (done.top mem)
    rw [spot _ fun eq => same (UScalar.eq_of_val_eq eq)] at now
    obtain ⟨y0,old,_⟩ := fit.own x (low x (inside x mem))
    obtain ⟨y1,now',a,_,_⟩ := done.kept _ _ old
    cases Option.some.inj (now.symm.trans now')
    rw [a]
    exact tops ((fit.tops x _ mem ⟨y0,old,rfl⟩).later done.kept done.grow)

/-- Every open row of an ordered body has final entries. -/
def Opened (b : graph.Graph) (s : scope.Scopes) (T : graph.Node → Prop) (D : Nat)
    (m : overlay.Map) (g : graph.Graph) : Prop :=
  ∀ i ∈ s.order.val, ∃ x v, g.bodies.val[i.val]? = some x ∧ g.rows.val[x.opens.val]? = some v ∧
    ∀ z ∈ v.val, Top b s T D m g z

/-- The open rows stay final while the program grows and keeps its bodies. -/
theorem Opened.later (prior : Opened b s T D m g) (grow : Grows g h)
    (bodies : h.bodies = g.bodies) (tops : ∀ z, Top b s T D m g z → Top b s T D u h z) :
    Opened b s T D u h := by
  intro i mem
  obtain ⟨x,v,body,row,all⟩ := prior i mem
  exact ⟨x,v,by rw [bodies]; exact body,before grow.rows row,fun z hit => tops z (all z hit)⟩

private theorem occurrences_of (ready : Ready b s) (aims : Aims b s T D)
    (vs : alloc.vec.Vec graph.Node) (used : ∀ n ∈ vs.val, Placed s n) :
    ∀ (i : Nat) (w : Usize) m g r, w.val = i → Hold b s T D m g → Opened b s T D m g →
      overlay.Map.level_loop0 m g f s vs w = .ok r →
        Hold b s T D r.1 r.2 ∧ Opened b s T D r.1 r.2 := by
  have low : ∀ n, Placed s n → n.val < b.nodes.val.length := fun n here => by
    cases ready.whole n here with
    | intro read _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose
  intro i
  induction i with
  | zero =>
    intro w m g r zero fit opened run
    rw [overlay.Map.level_loop0.eq_def,ite_eq_right (by scalar_tac)] at run
    cases Result.ok_injective run
    exact ⟨fit,opened⟩
  | succ i ih =>
    intro w m g r size fit opened run
    rw [overlay.Map.level_loop0.eq_def,ite_eq_left (by scalar_tac)] at run
    have less : (core.num.Usize.saturating_sub w 1#usize).val = i := by
      rw [RustM3.sub_val]
      simp [size]
    simp only [lift,bind_ok,fetch,deref_val] at run
    cases read : vs.val[(core.num.Usize.saturating_sub w 1#usize).val]? with
    | none =>
      rw [read] at run
      exact ih _ m g r less fit opened run
    | some n =>
      rw [read] at run
      dsimp only at run
      have here := used n (List.mem_of_getElem? read)
      obtain ⟨⟨new,u,g1⟩,step,run⟩ := returned run
      have done := detected ready aims fit (ready.whole n here) step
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
      obtain ⟨p,old,_⟩ := fit.own n (low n here)
      obtain ⟨q,now,_⟩ := done.kept _ _ old
      rw [now] at last
      simp only [bind_ok] at last
      obtain ⟨u2,put,last⟩ := returned last
      obtain ⟨q',at_,write⟩ := replaced_entry put
      have inner := (List.getElem?_eq_some_iff.mp now).choose
      change (RustM3.write u.places n {q with detected := z}).val[n.val]? = some q' at at_
      change u2.places.val =
        (RustM3.write u.places n {q with detected := z}).val.set n.val _ at write
      rw [RustM3.write_val,List.getElem?_set_self inner] at at_
      cases Option.some.inj at_
      rw [RustM3.write_val,List.set_set] at write
      obtain ⟨fit1,tops⟩ := fit.settle done here aims.inside low now write rfl rfl rfl
      exact ih _ u2 g1 r less fit1 (opened.later done.grow done.bodies tops) last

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

private theorem grows_put (i : graph.Instance) (a : graph.Algorithm) :
    Grows g (Lowering.put g i a) :=
  ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,by
    change (RustM3.write g.bodies i a).val.length = _
    rw [RustM3.write_val,List.length_set]⟩

private theorem top_out {z y : graph.Node} (tops : ∀ n z, T n → Out m n z → Top b s T D m g z)
    (top : Top b s T D m g z) (out : Out m z y) : Top b s T D m g y := by
  obtain ⟨p,read,origin,tree,way⟩ := top
  rcases way with mem | ⟨far,same⟩
  · exact tops z y mem out
  obtain ⟨q,again,rfl⟩ := out
  cases Option.some.inj (read.symm.trans again)
  rw [same]
  exact ⟨p,read,origin,tree,.inr ⟨far,same⟩⟩

/-- Publishing a body changes none of its open rows, because their entries are final. -/
theorem published {id : graph.Instance} (tops : ∀ n z, T n → Out m n z → Top b s T D m g z)
    (opened : Opened b s T D m g) (run : overlay.Map.publish m g id = .ok h) :
    Grows g h ∧ h.nodes = g.nodes ∧ Opened b s T D m h := by
  unfold overlay.Map.publish at run
  obtain ⟨a,found,run⟩ := returned run
  obtain ⟨⟨r,g1⟩,one,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨q,g2⟩,two,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨a1,back⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨v,w,old,new,pairs,grow,same,bodies⟩ := bundled one
  obtain ⟨_,_,_,_,_,grow2,same2,bodies2⟩ := bundled two
  have body := (Admit.body_iff g id a).mp found
  rw [edited edit]
  have all := (grow.trans grow2).trans (grows_put id {a1 with opens := r, output := q})
  refine ⟨all,same2.trans same,fun i mem => ?_⟩
  obtain ⟨x,y,here,row,tail⟩ := opened i mem
  have later : ∀ z, Top b s T D m g z → Top b s T D m
      (Lowering.put g2 id {a1 with opens := r, output := q}) z :=
    fun z top => top.later (.refl m) all
  have inside : id.val < g2.bodies.val.length := by
    rw [bodies2,bodies]
    exact (List.getElem?_eq_some_iff.mp body).choose
  by_cases eq : id.val = i.val
  · refine ⟨{a1 with opens := r, output := q},w,?_,before grow2.rows new,
      fun z hit => later z ?_⟩
    · change (RustM3.write g2.bodies id _).val[i.val]? = _
      rw [RustM3.write_val,← eq,List.getElem?_set_self inside]
    · rw [← eq] at here
      cases Option.some.inj (here.symm.trans body)
      cases Option.some.inj (row.symm.trans old)
      obtain ⟨j,low,rfl⟩ := List.mem_iff_getElem.mp hit
      have inner : j < v.val.length := pairs.length_eq.symm ▸ low
      exact top_out tops (tail _ (List.getElem_mem inner)) (pairs.get inner low)
  · refine ⟨x,y,?_,before (grow.trans grow2).rows row,fun z hit => later z (tail z hit)⟩
    change (RustM3.write g2.bodies id _).val[i.val]? = _
    rw [RustM3.write_val,List.getElem?_set_ne eq,bodies2,bodies]
    exact here

private theorem holders_of {id : graph.Instance}
    (tops : ∀ n z, T n → Out m n z → ∀ g, Grows c g → Top b s T D m g z) :
    ∀ (zs : List scope.Row) (it : core.slice.iter.Iter scope.Row) (g : graph.Graph)
      (prev : graph.Instance) r, Rest it zs → Grows c g → Opened b s T D m g →
      overlay.Map.level_loop1 it m g id prev = .ok r →
        Grows g r.1 ∧ r.1.nodes = g.nodes ∧ Opened b s T D m r.1 ∧ r.2 = id := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev r pending _ opened run
    rw [overlay.Map.level_loop1.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl g,rfl,opened,rfl⟩
  | cons z zs ih =>
    intro it g prev r pending past opened run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.level_loop1.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · obtain ⟨g1,publish,run⟩ := returned run
        obtain ⟨grow,same,opened1⟩ := published (fun n z mem out => tops n z mem out g past)
          opened publish
        obtain ⟨one,two,three,four⟩ := ih next g1 _ r later (past.trans grow) opened1 run
        exact ⟨grow.trans one,two.trans same,three,four⟩
      exact ih next g _ r later past opened run
    exact ih next g _ r later past opened run

private theorem level_of (ready : Ready b s) (aims : Aims b s T D) {id : graph.Instance} {r}
    (fit : Hold b s T D m g) (opened : Opened b s T D m g)
    (run : overlay.Map.level m g f s id = .ok r) :
    Hold b s T D r.1 r.2 ∧ Opened b s T D r.1 r.2 := by
  unfold overlay.Map.level at run
  obtain ⟨l,at_,run⟩ := returned run
  have read := (SourceScheduledTables.level_iff _).mp at_
  obtain ⟨⟨u,g1⟩,first,run⟩ := returned run
  obtain ⟨fit1,opened1⟩ := occurrences_of ready aims l.occurrences
    (fun n hit => ⟨l,List.mem_of_getElem? read,hit⟩) _ _ m g _ rfl fit opened first
  simp only [uncurry_apply_pair] at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs l.written)
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨⟨g2,id'⟩,second,last⟩ := returned run
  obtain ⟨grow2,same2,opened2,eq⟩ := holders_of (c := g1)
    (fun n z mem out g past => (fit1.tops n z mem out).later (.refl u) past)
    l.written.val it g1 id _ pending (.refl g1) opened1 second
  dsimp only at eq
  subst eq
  obtain ⟨g3,third,last⟩ := returned last
  obtain ⟨grow3,same3,opened3⟩ := published
    (fun n z mem out => (fit1.tops n z mem out).later (.refl u) grow2) opened2 third
  have nodes : g3.nodes = g1.nodes := same3.trans same2
  have carry : ∀ {h}, Grows g1 h → h.nodes = g1.nodes → Hold b s T D u h := fun grow same =>
    ⟨fit1.grow.trans grow,by rw [same]; exact fit1.size,fit1.own,fit1.same,
      fun Q closed n z d mem deep out => (fit1.copies Q closed n z d mem deep out).later
        (Steady.refl u).origins grow,
      fun n z mem out => (fit1.tops n z mem out).later (.refl u) grow⟩
  obtain ⟨x,found,last⟩ := returned last
  obtain ⟨e,_,last⟩ := returned last
  split at last
  · cases Result.ok_injective last
    exact ⟨carry (grow2.trans grow3) nodes,opened3⟩
  obtain ⟨it2,start2,last⟩ := returned last
  obtain ⟨list,build,last⟩ := returned last
  obtain ⟨⟨new,g4⟩,sign,last⟩ := returned last
  unfold graph.Graph.signature at sign
  obtain ⟨back,loop,sign⟩ := returned sign
  obtain ⟨ps,push,sign⟩ := returned sign
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective sign)
  obtain ⟨⟨a,put⟩,edit,last⟩ := returned last
  cases Result.ok_injective last
  have slot := SourceImage.PropertyOwners.slotOf edit
  rw [edited edit]
  have grow4 : Grows g3 (Lowering.put {g3 with patterns := ps} id'
      {a with parameters := alloc.vec.Vec.len g3.patterns}) :=
    Grows.trans (h := {g3 with patterns := ps})
      ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩ (grows_put _ _)
  refine ⟨carry ((grow2.trans grow3).trans grow4) nodes,fun i mem => ?_⟩
  obtain ⟨x,v,body,row,all⟩ := opened3 i mem
  have later := fun z hit => (all z hit).later (.refl u) grow4
  by_cases eq : id'.val = i.val
  · have body' : g3.bodies.val[id'.val]? = some x := by rw [eq]; exact body
    cases Option.some.inj (body'.symm.trans slot.1)
    refine ⟨{a with parameters := alloc.vec.Vec.len g3.patterns},v,?_,row,later⟩
    change (RustM3.write g3.bodies id' _).val[i.val]? = _
    rw [RustM3.write_val,← eq,List.getElem?_set_self (List.getElem?_eq_some_iff.mp body').choose]
  · refine ⟨x,v,?_,row,later⟩
    change (RustM3.write g3.bodies id' _).val[i.val]? = _
    rw [RustM3.write_val,List.getElem?_set_ne eq]
    exact body

private theorem levels_of (ready : Ready b s) (aims : Aims b s T D) :
    ∀ (ids : List graph.Instance) (it : core.slice.iter.Iter graph.Instance) (m : overlay.Map)
      (g : graph.Graph) r, Rest it ids → Hold b s T D m g → Opened b s T D m g →
      overlay.Map.detect_loop it m g f s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads = .ok r →
        Hold b s T D r.1 r.2 ∧ Opened b s T D r.1 r.2 := by
  intro ids
  induction ids with
  | nil =>
    intro it m g r pending fit opened run
    rw [overlay.Map.detect_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨fit,opened⟩
  | cons id ids ih =>
    intro it m g r pending fit opened run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.detect_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨u,h⟩,level,run⟩ := returned run
    obtain ⟨fit1,opened1⟩ := level_of ready aims fit opened level
    exact ih next u h r later fit1 opened1 run

/-- A loaded tree is its own copy. -/
private theorem loaded (closed : Closed b s Q) {x : overlay.Map}
    (fresh : ∀ n : graph.Node, n.val < b.nodes.val.length →
      ∃ p, x.places.val[n.val]? = some p ∧ p.origin = .Written n)
    (deep : Deep b d n) : Q n → Drawn x b Q d n := by
  induction deep with
  | @intro h n e xs read list _ ih =>
    intro here
    obtain ⟨p,place,origin⟩ := fresh n (List.getElem?_eq_some_iff.mp read).choose
    refine .intro read list place (fun q eq => ?_) fun x hit =>
      ih x hit (closed.parts n e xs here read list x hit)
    rw [origin] at eq
    cases eq
    exact here

/-- A detection from fresh places keeps every copy shallow, with its sources among the parts of
the copied expression. The open rows of the ordered bodies have final entries. -/
theorem detection_holds (ready : Ready b s) (aims : Aims b s T D) {old : overlay.Map} {x}
    (blank : overlay.Map.empty = .ok old) (extend : overlay.Map.extend old b = .ok x)
    (starts : ∀ i ∈ s.order.val, ∃ a v, b.bodies.val[i.val]? = some a ∧
      b.rows.val[a.opens.val]? = some v ∧ ∀ z ∈ v.val, T z)
    (run : overlay.Map.detect x b f s = .ok (m,g)) :
    Hold b s T D m g ∧ Opened b s T D m g := by
  obtain ⟨_,again,place⟩ := _root_.RustM4.Configured.fresh_map b blank
  cases Result.ok_injective (extend.symm.trans again)
  have none : old.places.val = [] := by
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    cases Result.ok_injective blank
    rfl
  have fresh := fun n : graph.Node => place.fresh n (by simp [none])
  have self : ∀ {n : graph.Node} {p}, n.val < b.nodes.val.length →
      x.places.val[n.val]? = some p → p.rewritten = n ∧ p.detected = n := by
    intro n p low read
    cases Option.some.inj (read.symm.trans (fresh n low))
    exact ⟨rfl,rfl⟩
  have low : ∀ n, Placed s n → n.val < b.nodes.val.length := fun n here => by
    cases ready.whole n here with
    | intro read _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose
  have own : ∀ n : graph.Node, n.val < b.nodes.val.length →
      ∃ p, x.places.val[n.val]? = some p ∧ p.origin = .Written n :=
    fun n low => ⟨_,fresh n low,rfl⟩
  have tops : ∀ n, T n → Top b s T D x b n := by
    intro n mem
    have inner := low n (aims.inside n mem)
    obtain ⟨d,le,deep⟩ := aims.deep n mem
    exact ⟨_,fresh n inner,⟨n,rfl,mem⟩,(loaded (.placed ready) own deep
      (aims.inside n mem)).weaken (by omega),.inl mem⟩
  have out : ∀ n z, n.val < b.nodes.val.length → Out x n z → z = n := by
    rintro n z inner ⟨p,read,rfl⟩
    exact (self inner read).1
  have start : Hold b s T D x b := by
    refine ⟨.refl b,place.size,own,fun n p here read => ?_,fun Q closed n z d mem deep at_ => ?_,
      fun n z mem at_ => ?_⟩
    · obtain ⟨one,two⟩ := self (low n here) read
      exact one.trans two.symm
    · rw [out n z (low n (closed.inside n mem)) at_]
      exact (loaded closed own deep mem).weaken (by omega)
    · rw [out n z (low n (aims.inside n mem)) at_]
      exact tops n mem
  unfold overlay.Map.detect at run
  obtain ⟨it,begun,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs s.order)
  cases Result.ok_injective (again.symm.trans begun)
  refine levels_of ready aims s.order.val it x b _ pending start (fun i mem => ?_) run
  obtain ⟨a,v,body,row,all⟩ := starts i mem
  exact ⟨a,v,body,row,fun z hit => tops z (all z hit)⟩

end RustM4.Configured.SourceLocating
