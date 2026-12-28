import Proofs.M4.HostCanonical
import Proofs.M4.HostSpace

/-! One closed submission that meets every premise of the host verdict. It
stores the program `[1, 1]` with one node for both items. -/

namespace RustM4.Host.Example

open Aeneas.Std katlang_kernel RustM2 Structural HostTree

/-- The record of the integer one. -/
theorem one : ∃ x : graph.Number, Heads.Integer x 1 := by
  have small : 6176 * 2^113 + 1 < 2^UScalarTy.U128.numBits := by simp [UScalarTy.numBits]
  refine ⟨UScalar.ofNatCore (6176 * 2^113 + 1) small,false,1,6176,1,
    ⟨by norm_num,by norm_num⟩,?_,rfl,by simp⟩
  rw [FiniteRecord,UScalar.ofNatCore_val_eq]
  simp

def pair : alloc.vec.Vec graph.Node :=
  .from [0#usize,0#usize] (by have := room; simp only [List.length_cons,List.length_nil]; omega)

@[simp] theorem pair_val : pair.val = [0#usize,0#usize] := by simp [pair]

/-- A submission that has only expressions and row lists. -/
def state (n : alloc.vec.Vec graph.Expression) (r : alloc.vec.Vec (alloc.vec.Vec graph.Node))
    (q : alloc.vec.Vec (alloc.vec.Vec graph.Pattern)) : host.Submission where
  arena :=
    { levels := .new _, next_identity := 0#usize, names := ⟨⟨.new _,.new _⟩,.new _⟩, nodes := n,
      rows := r, links := .new _, patterns := q, bodies := .new _, members := .new _ }
  access := .new _
  parents := .new _
  invalid := false

/-- The builder calls for the program. -/
theorem steps (x : graph.Number) : ∃ n r q, Built (state n r q) [] ∧
    n.val = [⟨.Number x,none,none⟩,⟨.List 1#usize,none,none⟩] ∧
    r.val = [alloc.vec.Vec.new _,pair] ∧ q.val = [alloc.vec.Vec.new _] := by
  have wide := room
  obtain ⟨r,row,rowVal⟩ := push (alloc.vec.Vec.new (alloc.vec.Vec graph.Node))
    (alloc.vec.Vec.new graph.Node) (by simp only [new_val,List.length_nil]; omega)
  obtain ⟨q,group,groupVal⟩ := push (alloc.vec.Vec.new (alloc.vec.Vec graph.Pattern))
    (alloc.vec.Vec.new graph.Pattern) (by simp only [new_val,List.length_nil]; omega)
  obtain ⟨n,first,firstVal⟩ := push (alloc.vec.Vec.new graph.Expression) ⟨.Number x,none,none⟩
    (by simp only [new_val,List.length_nil]; omega)
  obtain ⟨w,next,nextVal⟩ := push r pair
    (by simp only [rowVal,new_val,List.nil_append,List.length_singleton]; omega)
  obtain ⟨m,last,lastVal⟩ := push n ⟨.List 1#usize,none,none⟩
    (by simp only [firstVal,new_val,List.nil_append,List.length_singleton]; omega)
  have start : host.submission = .ok (state (.new _) r q) := by
    simp only [host.submission,graph.Graph.empty,graph.Names.new,catalog.Catalog.new,bind_ok,
      row,group,state]
  have two : host.Submission.expression (state (.new _) r q) (.Number x) none =
      .ok (alloc.vec.Vec.len (alloc.vec.Vec.new graph.Expression),state n r q) := by
    simp only [host.Submission.expression,host.term,host.site,graph.Graph.expression,bind_ok,
      uncurry_apply_pair,state,first]
  have three : host.Submission.rows (state n r q) pair =
      .ok (alloc.vec.Vec.len r,state n w q) := by
    simp only [host.Submission.rows,graph.Graph.bundle,bind_ok,uncurry_apply_pair,state,next]
  have four : host.Submission.expression (state n w q) (.List 1#usize) none =
      .ok (alloc.vec.Vec.len n,state m w q) := by
    simp only [host.Submission.expression,host.term,host.site,graph.Graph.expression,bind_ok,
      uncurry_apply_pair,state,last]
  exact ⟨m,w,q,.expr (.rows (.expr (.start start) two) three) four,
    by simp [lastVal,firstVal],by simp [nextVal,rowVal],by simp [groupVal]⟩

/-! The tree is shallow, whatever table describes it. -/

theorem bridge_small (g : graph.Graph) (q : Profile) (p t : Part) (next : List Arc) :
    bridge g q p t next ≤ 8 := by
  unfold bridge
  split <;> first | omega | (split_ifs <;> omega)

theorem deeper {g : graph.Graph} {d : Diagram} (layout : Layout g .Evaluation d) {p : Part}
    (here : p ∈ d.nodes) {n : Nat} (weight : d.weight p ≤ 5)
    (next : ∀ e ∈ d.edges p, ∀ k, n ≤ k → Below d e.part k) : ∀ k, n + 13 ≤ k → Below d p k := by
  intro k le
  have fee (e : Arc) (mem : e ∈ d.edges p) : d.extra p e.part ≤ 8 := by
    rw [layout.bridges p here e mem]
    exact bridge_small ..
  exact .node (by omega) (fun e mem => by have := fee e mem; omega)
    fun e mem => next e mem _ (by have := fee e mem; omega)

variable {g : graph.Graph} {x : graph.Number}

/-- The two expressions and the row list of the example. -/
structure Holds (g : graph.Graph) (x : graph.Number) : Prop where
  nodes : g.nodes.val = [⟨.Number x,none,none⟩,⟨.List 1#usize,none,none⟩]
  rows : g.rows.val = [alloc.vec.Vec.new _,pair]
  bodies : g.bodies.val = []

theorem Holds.kids (h : Holds g x) {b : Bool} {p : Part} {xs : List Arc} (kids : Children g b p xs) :
    (p = .Expr 1#usize → xs = [bare (.Rows 1#usize true)]) ∧
    (p = .Rows 1#usize true → xs = [rowEdge 0#usize,rowEdge 0#usize]) ∧
    (p = .Expr 0#usize → xs = []) := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    cases kids with
    | expr get _ =>
      rw [h.nodes] at get
      cases Option.some.inj get
      rfl
  · rintro rfl
    cases kids with
    | rows get =>
      rw [h.rows] at get
      cases Option.some.inj get
      rfl
  · rintro rfl
    cases kids with
    | expr get kids =>
      rw [h.nodes] at get
      cases Option.some.inj get
      cases kids
      rfl

theorem Holds.weight (h : Holds g x) {p : Part} {w : Nat} {s : Option graph.Site}
    (charge : Charge g .Evaluation none p w s)
    (here : p = .Expr 1#usize ∨ p = .Rows 1#usize true ∨ p = .Expr 0#usize) : w ≤ 5 := by
  rcases here with rfl|rfl|rfl
  · cases charge with
    | expr get =>
      rw [h.nodes] at get
      cases Option.some.inj get
      simp [frames]
  · cases charge with
    | rows => omega
  · cases charge with
    | expr get =>
      rw [h.nodes] at get
      cases Option.some.inj get
      simp [frames]

theorem Holds.shallow (h : Holds g x) {d : Diagram} (layout : Layout g .Evaluation d)
    (here : .Expr 1#usize ∈ d.nodes) : Below d (.Expr 1#usize) 300 := by
  have read (p : Part) (inside : p ∈ d.nodes)
      (which : p = .Expr 1#usize ∨ p = .Rows 1#usize true ∨ p = .Expr 0#usize) :
      d.weight p ≤ 5 ∧ (p = .Expr 1#usize → d.edges p = [bare (.Rows 1#usize true)]) ∧
      (p = .Rows 1#usize true → d.edges p = [rowEdge 0#usize,rowEdge 0#usize]) ∧
      (p = .Expr 0#usize → d.edges p = []) := by
    obtain ⟨_,charge⟩ := layout.charges p inside none
    refine ⟨h.weight charge which,?_⟩
    exact h.kids (layout.arcs p inside)
  obtain ⟨light,top,_⟩ := read _ here (.inl rfl)
  have second : preflight.Part.Rows 1#usize true ∈ d.nodes :=
    layout.closed _ here (bare (.Rows 1#usize true)) (by rw [top rfl]; simp)
  obtain ⟨light',_,middle,_⟩ := read _ second (.inr (.inl rfl))
  have third : preflight.Part.Expr 0#usize ∈ d.nodes :=
    layout.closed _ second (rowEdge 0#usize) (by rw [middle rfl]; simp)
  obtain ⟨light'',_,_,bottom⟩ := read _ third (.inr (.inr rfl))
  refine deeper layout here light (n := 26) ?_ 300 (by omega)
  rw [top rfl]
  intro e mem
  cases List.mem_singleton.mp mem
  refine deeper layout second light' (n := 13) ?_
  rw [middle rfl]
  intro e mem
  have : e = rowEdge 0#usize := by simpa using mem
  subst this
  refine deeper layout third light'' (n := 0) ?_
  rw [bottom rfl]
  simp

theorem canonical : KatLang.checkProgramAdmission (.listLiteral [.num 1,.num 1]) = .ok () := by
  simp [KatLang.checkProgramAdmission,KatLang.hostTokenViolation?,KatLang.scanHostProvenanceExpr,
    KatLang.declarationViolation?,KatLang.declarationConflict?,KatLang.declarationDifferences,
    KatLang.declarationDifferencesIn,KatLang.declarationDifferencesIn.go,
    KatLang.duplicateNameViolation?,KatLang.declarationOccurrencesExpr,KatLang.validateExprTree]
  rfl

/-- The expanded size counts the shared literal twice. -/
private theorem visits (h : Holds g x) :
    HostRules.Counted g (.Expr 1#usize) 11 := by
  have item : Children g true (.Expr 0#usize) [] :=
    .expr (e := ⟨.Number x,none,none⟩) (xs := []) (by simp [h.nodes]) rfl
  have list : Children g true (.Expr 1#usize) [bare (.Rows 1#usize true)] :=
    .expr (e := ⟨.List 1#usize,none,none⟩) (xs := pair.val.map (Ownership.tagged .Item))
      (by simp [h.nodes]) (by simp [Ownership.children,h.rows])
  have pairAt : Children g true (.Rows 1#usize true) [rowEdge 0#usize,rowEdge 0#usize] :=
    .rows (xs := pair) (by simp [h.rows])
  refine .node (p := .Expr 1#usize) (fun _ => 8) trivial list ?_
  intro e member
  obtain rfl := List.mem_singleton.mp member
  refine .node (p := .Rows 1#usize true) (fun _ => 2) trivial pairAt ?_
  intro a edge
  have eq : a = rowEdge 0#usize := by simpa using edge
  subst a
  exact .node (p := .Expr 0#usize) (fun _ => 0) trivial item (by simp)

/-- The premises of the host verdict can all hold. The verdict is then the
canonical one. -/
theorem shared : ∃ (s : host.Submission) (g : graph.Graph) (a : alloc.vec.Vec host.Access)
    (l : Admit.Labels), Built s [] ∧ Compact s ∧ HostTree.Representable g (.Expression 1#usize) ∧
      HostRules.ShortWalk g (.Expr 1#usize) ∧ Distinct g (.Expression 1#usize) ∧
      Image g a.val l (.Expression 1#usize) (.program (.listLiteral [.num 1,.num 1])) ∧
      host.submit s (.Expression 1#usize) = .ok ⟨g,a,.Expression 1#usize,.Admitted⟩ ∧
      Judged l g .Admitted (.program (.listLiteral [.num 1,.num 1])) ∧
      (∃ x, Holds g x) ∧ HostRules.PlainResult g (.Expr 1#usize) .Admitted := by
  have wide := room
  obtain ⟨x,integer⟩ := one
  obtain ⟨n,r,q,built,nodes,rows,patterns⟩ := steps x
  generalize whole : state n r q = s at built
  have parents : s.parents.val = [] := by rw [←whole]; simp [state]
  have access : s.access.val = [] := by rw [←whole]; simp [state]
  have words : s.arena.names.words.val = [] := by rw [←whole]; simp [state]
  have levels : s.arena.levels.val = [] := by rw [←whole]; simp [state]
  have bodies : s.arena.bodies.val = [] := by rw [←whole]; simp [state]
  have members : s.arena.members.val = [] := by rw [←whole]; simp [state]
  have links : s.arena.links.val = [] := by rw [←whole]; simp [state]
  have key : s.arena.next_identity = 0#usize := by rw [←whole]; rfl
  have flag : s.invalid = false := by rw [←whole]; rfl
  replace nodes : s.arena.nodes.val = [⟨.Number x,none,none⟩,⟨.List 1#usize,none,none⟩] := by
    rw [←whole]; exact nodes
  replace rows : s.arena.rows.val = [alloc.vec.Vec.new _,pair] := by rw [←whole]; exact rows
  replace patterns : s.arena.patterns.val = [alloc.vec.Vec.new _] := by rw [←whole]; exact patterns
  have small : Compact s := by
    constructor
    · constructor <;> simp [parents,access,levels,bodies,members,key,Registration.count]
    · constructor <;> simp [parents,levels,bodies,links,patterns,rows,nodes,Storage.cells]
      omega
    · constructor
      · constructor <;> simp [patterns,rows,bodies,Small]
        omega
      · simp [parents]
    · constructor <;> simp [parents,levels,bodies,patterns,rows,nodes,Storage.cells,
        Admit.Walk.total,Registration.count]
      omega
  have holds : Holds s.arena x := ⟨nodes,rows,bodies⟩
  obtain ⟨g,a,packedAt,first⟩ := Storage.verdict (.Expression 1#usize) built small
  rw [parents] at packedAt
  cases packedAt
  have good : WellFormed s (.Expression 1#usize) s.arena s.access := by
    refine ⟨flag,?_⟩
    simp [Bounds.Valid,Bounds.Starts,Bounds.Declarations,Bounds.Term,Bounds.Located,nodes,rows,
      links,patterns,bodies,members,access]
  rcases first with ⟨bad,_⟩|⟨_,d,layout,here,deep⟩
  · exact (bad good).elim
  rcases deep with ⟨deep,_⟩|⟨_,answer⟩
  · exact (deep (holds.shallow layout here)).elim
  have able : HostTree.Representable s.arena (.Expression 1#usize) := by
    intro b _ _
    refine ⟨by simp [words],?_,by simp [bodies],by simp [bodies]⟩
    intro n v y _ get eq
    have : v.term = .Number x ∨ v.term = .List 1#usize := by
      have := List.mem_of_getElem? get
      rw [nodes] at this
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl|rfl <;> simp
    rcases this with same|same <;> rw [same] at eq <;> cases eq
    exact ⟨1,integer⟩
  have short : HostRules.ShortWalk s.arena (.Expr 1#usize) :=
    ⟨bodies,by simp [HostRules.nodeUnits,nodes,bodies,patterns,members],
      by simp [HostRules.linkUnits,nodes,rows,patterns,links,members],11,visits holds,
      le_min (by have := RustM2.room; omega) (by omega),by decide⟩
  have distinct : Distinct s.arena (.Expression 1#usize) := by
    intro b xs _ _ _
    have : xs.filterMap (Admit.Walk.written s.arena) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro p _
      cases p <;> simp [Admit.Walk.written,bodies]
    simp [Admit.Walk.stamps,this]
  obtain ⟨l,stage,image⟩ := answer.image able
  have form : stage = .program (.listLiteral [.num 1,.num 1]) := by
    have number {n : graph.Node} (zero : n = 0#usize) {e} (view : View s.arena s.access.val l.word (.node n) (.expr e)) :
        e = .num 1 := by
      cases view with
      | node get view =>
        rw [nodes,zero] at get
        cases Option.some.inj get
        cases view with
        | number other => rw [Heads.Integer.unique other integer]
    cases image.program with
    | expression view =>
      cases view with
      | node get view =>
        rw [nodes] at get
        cases Option.some.inj get
        cases view with
        | list view =>
          cases view with
          | bundle get view =>
            rw [rows] at get
            cases Option.some.inj get
            cases view with
            | cons one rest =>
              cases rest with
              | cons two rest =>
                cases rest
                rw [number rfl one,number rfl two]
  subst form
  obtain ⟨v,run,_,paid,judged⟩ := answer.verdict (by rw [words];simp;omega) (.inl distinct)
  have judged := (judged l _ image fun _ _ _ _ => .inl distinct).resolve_left fun stop => stop.2.1 short
  have outcome := judged.outcome
  rw [Admit.tested,canonical] at outcome
  cases v with
  | Admitted => exact ⟨s,s.arena,s.access,l,built,small,able,short,distinct,image,run,judged,⟨x,holds⟩,paid (.no_bodies bodies trivial)⟩
  | Malformed | Structure | Incoming | Refused | Limit => exact outcome.elim

end RustM4.Host.Example
