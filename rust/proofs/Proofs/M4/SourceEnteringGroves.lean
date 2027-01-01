import Proofs.M4.SourceEnteringTrees

/-! The tree of a clause outlives every later step of the loader. A new document brings
records of its own, a mark changes no edge, and a splice redirects one call, or the
member that holds it, and no clause contains that call. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Discovery

variable {g h v : graph.Graph} {root i id : graph.Instance} {c j : Job} {n node : graph.Node}
  {xs js : List Job} {k u : Nat}

private theorem pick (tree : Compact g xs k u) (mem : j ∈ xs) :
    ∃ k' u', Compact g [j] k' u' ∧ u' ≤ u := by
  obtain ⟨_,rest,rfl⟩ := List.append_of_mem mem
  obtain ⟨_,_,_,_,_,right,_,_⟩ := tree.split
  obtain ⟨_,_,_,_,here,_,_,_⟩ := Compact.split (xs := [j]) (ys := rest) right
  exact ⟨_,_,here,by omega⟩

private theorem operands_later {x : Ownership.Address} {at_ : Usize} :
    operands n at_ (some x) = target x ++ [.rest n (RustM3.Layout.inc at_)] := by
  obtain ⟨_,s | p⟩ := x
  · rfl
  cases p <;> rfl

private theorem kids {e : graph.Expression} {es : List Ownership.Address}
    (read : g.nodes.val[n.val]? = some e) (order : Ownership.children g e.term = some es)
    (small : es.length ≤ Usize.max) : ∀ (m : Nat) {at_ : Usize} {k u : Nat},
      es.length - at_.val = m → Compact g [.rest n at_] k u → ∀ x ∈ es.drop at_.val,
        ∀ j ∈ target x, ∃ k' u', Compact g [j] k' u' ∧ u' ≤ u := by
  intro m
  induction m with
  | zero =>
    intro at_ k u eq _ x mem
    rw [List.drop_eq_nil_of_le (by omega)] at mem
    cases mem
  | succ m ih =>
    intro at_ k u eq tree x mem j hit
    cases tree with
    | rest read' order' inside _ =>
      cases Option.some.inj (read'.symm.trans read)
      cases Option.some.inj (order'.symm.trans order)
      have low : at_.val < es.length := by omega
      have next := RustM3.Layout.inc_val at_ (low.trans_le small)
      rw [List.getElem?_eq_getElem low,operands_later] at inside
      obtain ⟨_,_,_,_,first,later,_,_⟩ := inside.split
      rw [List.drop_eq_getElem_cons low] at mem
      rcases List.mem_cons.mp mem with rfl | more
      · obtain ⟨_,_,found,_⟩ := pick first hit
        exact ⟨_,_,found,by omega⟩
      obtain ⟨_,_,found,_⟩ := ih (by rw [next]; omega) later x (by rw [next]; exact more) j hit
      exact ⟨_,_,found,by omega⟩

/-- The tree of a scan holds the tree of each job that it meets. -/
theorem tree_within (safe : Absent.Readable g) (tree : Compact g [.body i] k u)
    (live : Needed g i j) : ∃ k' u', Compact g [j] k' u' ∧ u' ≤ u := by
  induction live with
  | start => exact ⟨_,_,tree,le_rfl⟩
  | @next r c src _ hit ih =>
    obtain ⟨_,_,here,_⟩ := ih
    cases src with
    | body read =>
      cases here with
      | body read' inside _ =>
        cases Option.some.inj (read'.symm.trans read)
        obtain ⟨_,_,found,_⟩ := pick inside hit
        exact ⟨_,_,found,by omega⟩
    | @row n e es read order =>
      by_cases block : ∃ b, e.term = .Block b
      · obtain ⟨b,eq⟩ := block
        rw [eq] at here hit
        cases List.mem_singleton.mp hit
        cases here with
        | row read' inside _ =>
          cases Option.some.inj (read'.symm.trans read)
          rw [eq] at inside
          exact ⟨_,_,inside,by omega⟩
      have parts : expression n es e.term = ⟨.row n,es.flatMap target,es.length + 2⟩ ∧
          nested n e.term = .rest n 0#usize := by
        cases eq : e.term
        case Block b => exact (block ⟨b,eq⟩).elim
        all_goals exact ⟨rfl,rfl⟩
      rw [parts.1] at here hit
      cases here with
      | row read' inside _ =>
        cases Option.some.inj (read'.symm.trans read)
        rw [parts.2] at inside
        obtain ⟨x,mem,at_⟩ := List.mem_flatMap.mp hit
        obtain ⟨_,again,small⟩ := safe.terms e (List.mem_of_getElem? read)
        cases Option.some.inj (again.symm.trans order)
        obtain ⟨_,_,found,_⟩ := kids read order small _ rfl inside x (by simpa using mem) c at_
        exact ⟨_,_,found,by omega⟩

/-- Graph `h` has each record that the scan from `i` reads in `g`. -/
structure Calm (g h : graph.Graph) (i : graph.Instance) : Prop where
  nodes : ∀ (n : graph.Node) e, Needed g i (.row n) → g.nodes.val[n.val]? = some e →
    h.nodes.val[n.val]? = some e
  bodies : ∀ (b : graph.Instance) a, Needed g i (.body b) → g.bodies.val[b.val]? = some a →
    ∃ z, h.bodies.val[b.val]? = some z ∧ z.module = a.module ∧ contents h z = contents g a
  kids : ∀ t es, Ownership.children g t = some es → Ownership.children h t = some es

theorem Calm.refl : Calm g g i :=
  ⟨fun _ _ _ read => read,fun _ a _ read => ⟨a,read,rfl,rfl⟩,fun _ _ read => read⟩

/-- Clause `i` is a finite tree, and no body in it is a module. -/
structure Grove (g : graph.Graph) (i : graph.Instance) : Prop where
  tree : ∃ k u, Plain g [.body i] k u ∧ u ≤ 800000000
  own : ∀ (b : graph.Instance) a, Needed g i (.body b) → g.bodies.val[b.val]? = some a →
    a.module = none

private theorem compact (tree : Plain g js k u) : Compact g js k u := by
  induction tree with
  | empty => exact .empty
  | body read _ _ _ inside tail => exact .body read inside tail
  | row read _ _ inside tail => exact .row read inside tail
  | rest read order _ _ inside tail => exact .rest read order inside tail

private theorem no_cursor {a : graph.Algorithm} {p : Usize} : .rest n p ∉ contents g a := by
  have none (r : graph.Rows) : .rest n p ∉ rowJobs g r := by
    intro mem
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq
  have field (m : graph.Member) : propJob g m ≠ .rest n p := by
    unfold propJob
    split <;> exact nofun
  intro mem
  rcases List.mem_append.mp mem with first | later
  · exact none _ first
  split at later
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp later
    cases eq
  rcases List.mem_append.mp later with property | last
  · obtain ⟨m,_,eq⟩ := List.mem_map.mp property
    exact field m eq
  exact none _ last

/-- The same tree stands in the later graph. -/
private theorem Calm.tree (calm : Calm g h i)
    (own : ∀ (b : graph.Instance) a, Needed g i (.body b) → g.bodies.val[b.val]? = some a →
      a.module = none) (tree : Compact g js k u) :
    (∀ j ∈ js, (∀ n p, j ≠ .rest n p) → Needed g i j) →
      (∀ n p, .rest n p ∈ js → Needed g i (.row n)) → Plain h js k u := by
  induction tree with
  | empty => exact fun _ _ => .empty
  | body read _ _ inside tail =>
    intro live cursor
    have here := live _ List.mem_cons_self (by nofun)
    obtain ⟨z,place,module,same⟩ := calm.bodies _ _ here read
    refine .body place (module.trans (own _ _ here read)) ?_
      (tail (fun j mem => live j (List.mem_cons_of_mem _ mem))
        fun n p mem => cursor n p (List.mem_cons_of_mem _ mem))
    rw [same]
    exact inside (fun j mem _ => .next (.body read) here mem) fun n p mem => (no_cursor mem).elim
  | @row n e xs _ _ _ _ read _ _ inside tail =>
    intro live cursor
    have here := live _ List.mem_cons_self (by nofun)
    refine .row (calm.nodes _ _ here read) (inside ?_ ?_)
      (tail (fun j mem => live j (List.mem_cons_of_mem _ mem))
        fun n p mem => cursor n p (List.mem_cons_of_mem _ mem))
    · intro j mem free
      cases List.mem_singleton.mp mem
      cases term : e.term <;> rw [term] at free <;> try exact (free _ _ rfl).elim
      have item := Written.row read (es := []) (by rw [term]; rfl)
      rw [term] at item
      exact .next item here List.mem_cons_self
    intro m p mem
    have eq := List.mem_singleton.mp mem
    cases term : e.term <;> rw [term] at eq <;> cases eq <;> exact here
  | @rest n at_ e es xs _ _ _ _ read order _ _ inside tail =>
    intro live cursor
    have here := cursor _ _ List.mem_cons_self
    refine .rest (calm.nodes _ _ here read) (calm.kids _ _ order) (inside ?_ ?_)
      (tail (fun j mem => live j (List.mem_cons_of_mem _ mem))
        fun n p mem => cursor n p (List.mem_cons_of_mem _ mem))
    · intro j mem free
      cases hit : es[at_.val]? with
      | none => rw [hit] at mem; cases mem
      | some x =>
        rw [hit,operands_later] at mem
        rcases List.mem_append.mp mem with first | last
        · have shape : expression n es e.term = ⟨.row n,es.flatMap target,es.length + 2⟩ := by
            cases term : e.term
            case Block b =>
              rw [term] at order
              cases Option.some.inj order
              cases hit
            all_goals rfl
          have item := Written.row read order
          rw [shape] at item
          exact .next item here (List.mem_flatMap.mpr ⟨x,List.mem_of_getElem? hit,first⟩)
        cases List.mem_singleton.mp last
        exact (free _ _ rfl).elim
    intro m p mem
    cases hit : es[at_.val]? with
    | none => rw [hit] at mem; cases mem
    | some x =>
      rw [hit,operands_later] at mem
      rcases List.mem_append.mp mem with first | last
      · unfold Discovery.target at first
        split at first
        · cases first
        cases List.mem_singleton.mp first
      cases List.mem_singleton.mp last
      exact here

/-- A tree without modules, from what its scan reads. -/
theorem Grove.start (tree : Compact g [.body i] k u) (few : u ≤ 800000000)
    (own : ∀ (b : graph.Instance) a, Needed g i (.body b) → g.bodies.val[b.val]? = some a →
      a.module = none) : Grove g i := by
  refine ⟨⟨k,u,Calm.refl.tree own tree ?_ ?_,few⟩,own⟩
  · intro j mem _
    cases List.mem_singleton.mp mem
    exact .start
  intro n p mem
  cases List.mem_singleton.mp mem

/-- The scan of a later graph meets nothing new below the clause. -/
theorem Calm.back (calm : Calm g h i) (safe : Absent.Readable g)
    (tree : Compact g [.body i] k u) (live : Needed h i j) : Needed g i j := by
  induction live with
  | start => exact .start
  | @next r c src _ hit ih =>
    obtain ⟨_,_,here,_⟩ := tree_within safe tree ih
    cases src with
    | body read =>
      cases here with
      | body old _ _ =>
        obtain ⟨_,place,_,same⟩ := calm.bodies _ _ ih old
        cases Option.some.inj (place.symm.trans read)
        refine .next (.body old) ih ?_
        rw [← same]
        exact hit
    | @row n e es read order =>
      have head : (expression n es e.term).head = .row n := by cases e.term <;> rfl
      rw [head] at ih here
      cases here with
      | row old _ _ =>
        cases Option.some.inj ((calm.nodes _ _ ih old).symm.trans read)
        obtain ⟨_,prior,_⟩ := safe.terms e (List.mem_of_getElem? old)
        cases Option.some.inj ((calm.kids _ _ prior).symm.trans order)
        exact .next (.row old prior) (by rw [head]; exact ih) hit

theorem Grove.move (grove : Grove g i) (safe : Absent.Readable g) (calm : Calm g h i) :
    Grove h i ∧ ∀ j, Needed h i j → Needed g i j := by
  obtain ⟨⟨k,u,tree,few⟩,own⟩ := grove
  have shape := compact tree
  have back : ∀ j, Needed h i j → Needed g i j := fun _ => calm.back safe shape
  refine ⟨⟨⟨k,u,calm.tree own shape ?_ ?_,few⟩,fun b a live read => ?_⟩,back⟩
  · intro j mem _
    cases List.mem_singleton.mp mem
    exact .start
  · intro n p mem
    cases List.mem_singleton.mp mem
  have live := back _ live
  obtain ⟨_,_,here,_⟩ := tree_within safe shape live
  cases here with
  | body old _ _ =>
    obtain ⟨_,place,module,_⟩ := calm.bodies _ _ live old
    cases Option.some.inj (place.symm.trans read)
    exact module.trans (own _ _ live old)

/-- A part of such a tree is one again. -/
theorem Grove.within (grove : Grove g root) (safe : Absent.Readable g)
    (live : Needed g root (.body i)) : Grove g i := by
  obtain ⟨⟨_,_,tree,few⟩,own⟩ := grove
  obtain ⟨_,_,mine,less⟩ := tree_within safe (compact tree) live
  exact Grove.start mine (less.trans few) fun b a below => own b a (needed_within live below)

/-- Each record that the scan of a clause reads is stored. -/
theorem Grove.stored (grove : Grove g i) (safe : Absent.Readable g) :
    (∀ b : graph.Instance, Needed g i (.body b) → b.val < g.bodies.val.length) ∧
      ∀ n : graph.Node, Needed g i (.row n) → n.val < g.nodes.val.length := by
  obtain ⟨⟨_,_,tree,_⟩,_⟩ := grove
  refine ⟨fun b live => ?_,fun n live => ?_⟩ <;>
    obtain ⟨_,_,here,_⟩ := tree_within safe (compact tree) live
  · cases here with
    | body read _ _ => exact (List.getElem?_eq_some_iff.mp read).choose
  cases here with
  | row read _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

end RustM4.Configured.SourceEntering
