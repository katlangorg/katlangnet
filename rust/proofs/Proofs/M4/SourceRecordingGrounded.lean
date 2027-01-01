import Proofs.M4.SourceRecordingDetect
import Proofs.M4.HostLayout

/-! Parts with a finite tree below them. In a program whose parts are all
stored, these are exactly the parts of a finite height. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural

variable {g h : graph.Graph} {p : Part} {xs ys : List Arc} {n : graph.Node} {r : graph.Rows}
  {ps : graph.Patterns} {q : Profile} {d : Diagram} {m : Nat}

/-- Only finitely many parts lie below a part. -/
inductive Grounded (g : graph.Graph) : Part → Prop
  | intro {p : Part} {xs : List Arc} (read : Children g false p xs)
      (below : ∀ e ∈ xs, Grounded g e.part) : Grounded g p

private theorem same_members {is} (one : List.Forall₂ (memberEdge g) is xs) :
    ∀ ys, List.Forall₂ (memberEdge g) is ys → xs = ys := by
  induction one with
  | nil =>
    intro ys two
    cases two
    rfl
  | cons head _ ih =>
    intro ys two
    cases two with
    | cons other rest =>
      obtain ⟨_,_,one,two,rfl⟩ := head
      obtain ⟨_,_,three,four,rfl⟩ := other
      cases Option.some.inj (one.symm.trans three)
      cases Option.some.inj (two.symm.trans four)
      rw [ih _ rest]

/-- The edges of a part are unique. -/
private theorem same_children (one : Children g false p xs) (two : Children g false p ys) :
    xs = ys := by
  cases one with
  | body read rel _ =>
    cases two with
    | body again other _ =>
      cases Option.some.inj (read.symm.trans again)
      rw [same_members rel _ other]
  | level at_ read rel _ =>
    cases two with
    | level at' again other _ =>
      cases Option.some.inj (at_.symm.trans at')
      cases Option.some.inj (read.symm.trans again)
      rw [same_members rel _ other]
  | expr read parts =>
    cases two with
    | expr again other =>
      cases Option.some.inj (read.symm.trans again)
      cases Option.some.inj (parts.symm.trans other)
      rfl
  | rows read =>
    cases two with
    | rows again =>
      cases Option.some.inj (read.symm.trans again)
      rfl
  | patterns read =>
    cases two with
    | patterns again =>
      cases Option.some.inj (read.symm.trans again)
      rfl
  | head =>
    cases two
    rfl

/-- The children of a finite part are finite. -/
theorem Grounded.parts (G : Grounded g p) (read : Children g false p ys) :
    ∀ e ∈ ys, Grounded g e.part := by
  cases G with
  | intro again below =>
    rw [same_children read again]
    exact below

theorem grounded_rows {v : alloc.vec.Vec graph.Node} {b} (read : g.rows.val[r.val]? = some v) :
    Grounded g (.Rows r b) ↔ ∀ x ∈ v.val, Grounded g (.Expr x) := by
  constructor
  · intro G x hit
    exact G.parts (.rows read) (rowEdge x) (List.mem_map_of_mem hit)
  · intro all
    refine .intro (.rows read) fun e hit => ?_
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    exact all x mem

private theorem every {P : graph.Node → Prop} {v : List graph.Node} :
    (∀ x ∈ Ownership.arguments v, P x.1) ↔ ∀ x ∈ v, P x := by
  refine ⟨fun all x hit => ?_,fun all x hit => all _ (arguments_mem hit)⟩
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
  exact all (x,.inl i) (List.mem_map.mpr ⟨(x,i),List.mem_zipIdx_iff_getElem?.mpr read,rfl⟩)

/-- The edges of a term lead to its parts and to the body of a block. -/
private theorem term_parts {t : graph.Term} {es} (parts : Ownership.children g t = some es) :
    (∀ e ∈ termEdges t es, Grounded g e.part) ↔
      (∀ x ∈ es, Grounded g (.Expr x.1)) ∧ ∀ i, t = .Block i → Grounded g (.Body i) := by
  cases t
  case Dot a b c o k =>
    cases o with
    | none =>
      cases parts
      simp [termEdges,rowEdge,bare,Ownership.tagged]
    | some r =>
      simp only [Ownership.children,Option.map_eq_some_iff] at parts
      obtain ⟨v,read,rfl⟩ := parts
      have all := every (P := fun x => Grounded g (.Expr x)) (v := v.val)
      simp only [termEdges,rowEdge,bare,Ownership.tagged,Option.toList,List.map_cons,List.map_nil,
        List.forall_mem_cons,grounded_rows read,all,reduceCtorEq,false_implies,implies_true,and_true]
      simp
  case Call a r =>
    simp only [Ownership.children,Option.map_eq_some_iff] at parts
    obtain ⟨v,read,rfl⟩ := parts
    have all := every (P := fun x => Grounded g (.Expr x)) (v := v.val)
    simp only [termEdges,rowEdge,bare,Ownership.tagged,
      List.forall_mem_cons,grounded_rows read,all,reduceCtorEq,false_implies,implies_true,and_true]
    simp
  case Comparison a k =>
    simp only [Ownership.children,Option.map_eq_some_iff] at parts
    obtain ⟨v,read,rfl⟩ := parts
    simp [termEdges,rowEdge,bare,Ownership.tagged]
  all_goals
    simp only [Ownership.children,Option.map_eq_some_iff,Option.some.injEq] at parts
  all_goals first
    | subst parts
      simp [termEdges,rowEdge,bare,Ownership.tagged]
    | obtain ⟨v,read,rfl⟩ := parts
      simp [termEdges,rowEdge,bare,Ownership.tagged,grounded_rows read]

/-- A finite expression is stored and its children and its block are finite. -/
theorem Grounded.expr (G : Grounded g (.Expr n)) : ∃ e es, g.nodes.val[n.val]? = some e ∧
    Ownership.children g e.term = some es ∧ (∀ x ∈ es, Grounded g (.Expr x.1)) ∧
      ∀ i, e.term = .Block i → Grounded g (.Body i) := by
  cases G with
  | intro read below =>
    cases read with
    | expr read parts => exact ⟨_,_,read,parts,(term_parts parts).mp below⟩

/-- An expression over finite children is finite. -/
theorem grounded_expr {e : graph.Expression} {es} (read : g.nodes.val[n.val]? = some e)
    (parts : Ownership.children g e.term = some es) (below : ∀ x ∈ es, Grounded g (.Expr x.1))
    (block : ∀ i, e.term = .Block i → Grounded g (.Body i)) : Grounded g (.Expr n) :=
  .intro (.expr read parts) ((term_parts parts).mpr ⟨below,block⟩)

/-- A finite list of patterns has finitely many parts when list zero is empty. -/
theorem grounded_patterns (zero : ∃ v, g.patterns.val[(0#usize : Usize).val]? = some v ∧ v.val = [])
    {v : alloc.vec.Vec graph.Pattern} {ys} (read : g.patterns.val[ps.val]? = some v)
    (flat : Patterns.Expansion g v.val ys) : Grounded g (.Patterns ps) := by
  have first : Grounded g (.Patterns 0#usize) := by
    obtain ⟨v,read,empty⟩ := zero
    refine .intro (.patterns read) ?_
    rw [empty]
    nofun
  have all {xs ys} (flat : Patterns.Expansion g xs ys) :
      ∀ e ∈ xs.map subgroup, Grounded g e.part := by
    induction flat with
    | empty => nofun
    | @node p _ _ _ _ link _ _ one two =>
      intro e hit
      rcases List.mem_cons.mp hit with rfl | hit
      · cases kind : p.kind
        all_goals simp only [subgroup,kind,bare]
        all_goals simp only [Patterns.child,kind,Patterns.Contents] at link
        all_goals first
          | exact first
          | obtain ⟨w,at_,rfl⟩ := link
            exact .intro (.patterns at_) one
      · exact two e hit
  exact .intro (.patterns read) (all flat)

/-- A part of a finite height has finitely many parts. -/
theorem grounded_below (form : Layout g q d) (below : Below d p m) : p ∈ d.nodes → Grounded g p := by
  induction below with
  | node _ _ _ ih =>
    intro here
    exact .intro (form.arcs _ here) fun e hit => ih e hit (form.closed _ here e hit)

private theorem stored (read : Children g false p xs)
    (all : ∀ e ∈ xs, Host.Storage.InRange g e.part) : Host.Storage.InRange g p := by
  cases read with
  | body read => exact (List.getElem?_eq_some_iff.mp read).choose
  | level read => exact (List.getElem?_eq_some_iff.mp read).choose
  | expr read => exact (List.getElem?_eq_some_iff.mp read).choose
  | rows read => exact (List.getElem?_eq_some_iff.mp read).choose
  | patterns read => exact (List.getElem?_eq_some_iff.mp read).choose
  | head => exact all _ (.head _)

/-- A finite part is stored. -/
theorem Grounded.stored (G : Grounded g p) : Host.Storage.InRange g p := by
  induction G with
  | intro read _ ih => exact SourceRecording.stored read ih

/-- When all stored parts are nodes of the layout, a finite part has a height in it. -/
theorem Grounded.height (form : Layout g q d) (all : d.nodes = Host.Storage.vertices g)
    (G : Grounded g p) : ∃ m, Below d p m := by
  induction G with
  | @intro p xs read below ih =>
    have here : p ∈ d.nodes := by
      rw [all]
      exact (Host.Storage.within ..).mpr (Grounded.intro read below).stored
    have same := same_children (form.arcs p here) read
    have pick : ∀ e : Arc, ∃ m, e ∈ xs → Below d e.part m := by
      intro e
      by_cases hit : e ∈ xs
      · obtain ⟨m,low⟩ := ih e hit
        exact ⟨m,fun _ => low⟩
      · exact ⟨0,fun h => absurd h hit⟩
    choose f low using pick
    have most (e) (hit : e ∈ xs) :
        d.extra p e.part + f e ≤ (xs.map fun e => d.extra p e.part + f e).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => d.extra p e.part + f e) hit)
    refine ⟨d.weight p + (xs.map fun e => d.extra p e.part + f e).sum,
      .node (by omega) (fun e hit => ?_) fun e hit => ?_⟩
    · rw [same] at hit
      have := most e hit
      omega
    · rw [same] at hit
      have := most e hit
      exact (low e hit).raise (by omega)

private theorem moved {u : Diagram} (edges : u.edges = d.edges)
    (weight : u.weight = d.weight) (extra : u.extra = d.extra) (h : Below d p m) : Below u p m := by
  induction h with
  | node afford fees _ ih =>
    exact .node (by rwa [weight]) (by rwa [edges,weight,extra]) (by rwa [edges,weight,extra])

/-- The parts of a finite height form a closed diagram. -/
theorem founded {s : scope.Scopes} (form : Layout g q d) (all : d.nodes = Host.Storage.vertices g)
    (order : ∀ i ∈ s.order.val, Grounded g (.Body i))
    (uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Grounded g (.Expr n)) : Founded s g := by
  classical
  have mem {x : Part} (G : Grounded g x) : x ∈ d.nodes := by
    rw [all]
    exact (Host.Storage.within ..).mpr G.stored
  have inside {x : Part} : x ∈ d.nodes.filter (fun x => decide (Grounded g x)) ↔
      x ∈ d.nodes ∧ Grounded g x := by simp
  refine ⟨q,{d with nodes := d.nodes.filter fun x => decide (Grounded g x)},⟨?_,
    fun x hit => form.bounded x (inside.mp hit).1,fun x hit => form.arcs x (inside.mp hit).1,
    fun x hit e edge => ?_,fun x hit => form.charges x (inside.mp hit).1,
    fun x hit => form.bridges x (inside.mp hit).1⟩,
    fun i hit => inside.mpr ⟨mem (order i hit),order i hit⟩,
    fun l hit n use => inside.mpr ⟨mem (uses l hit n use),uses l hit n use⟩,fun x hit => ?_⟩
  · have small := form.capacity
    have less := List.length_filter_le (fun x => decide (Grounded g x)) d.nodes
    change (d.nodes.filter _).length + 2 ≤ _
    omega
  · obtain ⟨here,G⟩ := inside.mp hit
    have next := G.parts (form.arcs x here) e edge
    exact inside.mpr ⟨mem next,next⟩
  · obtain ⟨m,low⟩ := (inside.mp hit).2.height form all
    exact ⟨m,moved (d := d) rfl rfl rfl low⟩

end RustM4.Configured.SourceRecording
