import Proofs.M4.TreeFields
import Proofs.M4.TreeShared
import Proofs.M4.CoreFields

/-! Two stored algorithms with one identity, and the canonical algorithms
behind them. If the kernel finds no difference, the canonical rule finds
none. The way back needs two facts: equal integers are stored in one form,
and the canonical printer separates two written forms. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef CondBranch ParameterPattern DeclarationOccurrence
  aliasTargetsAgree writtenExprsAgree writtenExprListsAgree declarationMembersAgree
  declarationMemberListsAgree declarationBranchesAgree branchListsAgree blocksWiredAlike)
open CoreTree (Item Agree Alike)
open Structural ParentGraph Admit.Walk
open Written (Occurrence Form Variant Shared)
open Written.Keys (Labels Faithful)

variable {g : graph.Graph} {acc : Slice host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part} {xs : List preflight.Part} {lab : Labels} {P : Prop}

theorem Mirror.trans {a b c : Prop} (h : Mirror P a b) (h' : Mirror P b c) : Mirror P a c :=
  ⟨fun x => h'.sound (h.sound x),fun p x => h.complete p (h'.complete p x)⟩

/-! The canonical comparisons. -/

theorem view_agree (printed : P → Printed) {e f : Expr} :
    Mirror P (e.writtenTargetView = f.writtenTargetView) (aliasTargetsAgree e f = true) :=
  ⟨fun same => by simp [aliasTargetsAgree,same],
    fun p h => (printed p).expressions _ _ (beq_iff_eq.mp h)⟩

theorem expr_agree (printed : P → Printed) {e f : Expr} :
    Mirror P (Agree e f) (writtenExprsAgree e f = true) := by
  refine ((view_agree printed).and (.exact Iff.rfl)).of Iff.rfl ?_
  rw [writtenExprsAgree,Bool.and_eq_true]

theorem exprs_agree (printed : P → Printed) {es fs : List Expr} :
    Mirror P (List.Forall₂ Agree es fs) (writtenExprListsAgree es fs = true) := by
  induction es generalizing fs with
  | nil => cases fs <;> exact .exact (by simp [writtenExprListsAgree])
  | cons e es ih =>
    cases fs with
    | nil => exact .exact (by simp [writtenExprListsAgree])
    | cons f fs =>
      exact ((expr_agree printed).and ih).of List.forall₂_cons
        (by rw [writtenExprListsAgree,Bool.and_eq_true])

theorem member_agree (printed : P → Printed) {p q : PropDef} :
    Mirror P (Shares p q) (declarationMembersAgree p q = true) := by
  have inner := view_agree printed (e := .algorithmExpr p.alg) (f := .algorithmExpr q.alg)
  constructor
  · rintro ⟨a,b,⟨c,e⟩,f,h⟩
    simp [declarationMembersAgree,KatLang.aliasMembersAgree,a,b,c,e,h,inner.sound f]
  · intro p same
    simp only [declarationMembersAgree,KatLang.aliasMembersAgree,Bool.and_eq_true,beq_iff_eq] at same
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,h⟩ := same
    exact ⟨a,b,⟨c,e⟩,inner.complete p f,h⟩

theorem members_agree (printed : P → Printed) {ps qs : List PropDef} :
    Mirror P (List.Forall₂ Shares ps qs) (declarationMemberListsAgree ps qs = true) := by
  induction ps generalizing qs with
  | nil => cases qs <;> exact .exact (by simp [declarationMemberListsAgree])
  | cons p ps ih =>
    cases qs with
    | nil => exact .exact (by simp [declarationMemberListsAgree])
    | cons q qs =>
      exact ((member_agree printed).and ih).of List.forall₂_cons
        (by rw [declarationMemberListsAgree,Bool.and_eq_true])

theorem clauses_agree (printed : P → Printed) {bs cs : List CondBranch} :
    Mirror P (List.Forall₂ SameClause bs cs) (declarationBranchesAgree bs cs = true) := by
  induction bs generalizing cs with
  | nil => cases cs <;> exact .exact (by simp [declarationBranchesAgree,branchListsAgree,blocksWiredAlike])
  | cons b bs ih =>
    cases cs with
    | nil => exact .exact (by simp [declarationBranchesAgree,branchListsAgree])
    | cons c cs =>
      have one : Mirror P (SameClause b c) ((reprStr b.pattern = reprStr c.pattern) ∧
          aliasTargetsAgree (.algorithmExpr b.body) (.algorithmExpr c.body) = true ∧
            KatLang.sameBlockWiring b.body c.body = true) :=
        Mirror.and ⟨fun same => by rw [same],fun p h => (printed p).heads _ _ h⟩
          ((view_agree printed).and (.exact Iff.rfl))
      refine (one.and ih).of List.forall₂_cons ?_
      simp only [declarationBranchesAgree,branchListsAgree,List.map_cons,blocksWiredAlike,
        Bool.and_eq_true,beq_iff_eq]
      tauto

theorem parameters_agree (printed : P → Printed) {ps qs : List ParameterPattern} :
    Mirror P (ps = qs) ((reprStr ps != reprStr qs) = false) :=
  ⟨fun same => by simp [same],
    fun p h => (printed p).parameters _ _ (by simpa using h)⟩

/-! Two occurrences. -/

/-- The occurrence that the kernel compares for a stored algorithm. -/
def occurrence (lab : Labels) (i : graph.Instance) (x : graph.Algorithm) : Occurrence :=
  ⟨i,x.identity,lab 3#usize i,lab 1#usize x.opens,Written.Keys.format lab i x⟩

/-- The canonical occurrence of an algorithm. -/
def level (a : Algorithm) : DeclarationOccurrence := ⟨a.declarationId,some a,a.opens,a.props⟩

/-- The parts of two bodies beside their lists. -/
def Bodies (P : Prop) : Form → Form → Option Algorithm → Option Algorithm → Prop
  | .rows p x,.rows q y,some (.mk _ ps _ _ xs _),some (.mk _ qs _ _ ys _) =>
    Mirror P (p = q) ((reprStr ps != reprStr qs) = false) ∧
      Mirror P (x = y) (writtenExprListsAgree xs ys = true)
  | .family x,.family y,some (.conditional _ _ xs _),some (.conditional _ _ ys _) =>
    Mirror P (x = y) (declarationBranchesAgree xs ys = true)
  | .link x _,.link y _,some (.alias _ _ _ e _ _),some (.alias _ _ _ f _ _) =>
    Mirror P (x = y) (writtenExprsAgree e f = true)
  | _,_,_,_ => True

/-- Two occurrences in the kernel and in the canonical model. -/
structure Compared (P : Prop) (x y : Occurrence) (a b : DeclarationOccurrence) : Prop where
  first : Variant x.form a.algorithm
  second : Variant y.form b.algorithm
  members : Mirror P (x.members = y.members) (declarationMemberListsAgree a.props b.props = true)
  opens : Mirror P (x.opens = y.opens) (writtenExprListsAgree a.opens b.opens = true)
  bodies : Bodies P x.form y.form a.algorithm b.algorithm

theorem Mirror.decide {u v : Usize} {b : Bool} (h : Mirror P (u = v) (b = true)) (p : P) :
    b = (u == v) := by
  rw [Bool.eq_iff_iff,beq_iff_eq]
  exact ⟨h.complete p,h.sound⟩

theorem Mirror.reject {u v : Usize} {b : Bool} (h : Mirror P (u = v) (b = false)) (p : P) :
    b = (u != v) := by
  rw [Bool.eq_iff_iff,bne_iff_ne]
  constructor
  · intro yes same
    rw [h.sound same] at yes
    cases yes
  · intro no
    cases b with
    | true => rfl
    | false => exact (no (h.complete p rfl)).elim

theorem Compared.shared {x y : Occurrence} {a b : DeclarationOccurrence} (h : Compared P x y a b)
    (p : P) : Shared x y a b := by
  refine ⟨h.first,h.second,h.members.decide p,h.opens.decide p,?_⟩
  have bodies := h.bodies
  have first := h.first
  have second := h.second
  generalize x.form = f at first bodies ⊢
  generalize y.form = k at second bodies ⊢
  generalize a.algorithm = u at first bodies ⊢
  generalize b.algorithm = v at second bodies ⊢
  cases first <;> cases second <;> simp only [Bodies,Written.commonParts] at bodies ⊢
  · exact ⟨bodies.1.reject p,bodies.2.decide p⟩
  · exact bodies.decide p
  · exact bodies.decide p

theorem pass {c : Prop} [Decidable c] {v : admission.Field} {w : Option admission.Field}
    (h : (if ¬c then some v else w) = none) : c ∧ w = none := by
  split at h
  · cases h
  · exact ⟨by_contra ‹_›,h⟩

theorem pass_last {c : Prop} [Decidable c] {v : admission.Field}
    (h : (if c then none else some v) = none) : c := by
  split at h
  · assumption
  · cases h

/-- What the kernel accepts, the canonical rule accepts. -/
theorem Compared.quiet {x y : Occurrence} {a b : DeclarationOccurrence} (h : Compared P x y a b)
    (none' : Written.difference x y = none) : KatLang.declarationDifference? a b = none := by
  obtain ⟨first,second,members,opens,bodies⟩ := h
  unfold Written.difference at none'
  unfold KatLang.declarationDifference?
  generalize x.form = f at first bodies none' ⊢
  generalize y.form = k at second bodies none' ⊢
  generalize a.algorithm = u at first bodies ⊢
  generalize b.algorithm = v at second bodies ⊢
  cases first <;> cases second <;> simp only [Bodies] at bodies <;> obtain ⟨one,rest⟩ := pass none' <;>
    obtain ⟨two,rest⟩ := pass rest
  · obtain ⟨three,rest⟩ := pass rest
    obtain ⟨four,_⟩ := pass rest
    simp [members.sound one,opens.sound two,KatLang.declarationBodyDifference?,
      bodies.1.sound three,bodies.2.sound four]
  · cases rest
  · cases rest
  · cases rest
  · simp [members.sound one,opens.sound two,KatLang.declarationBodyDifference?,
      bodies.sound (pass_last rest)]
  · cases rest
  · cases rest
  · cases rest
  · obtain ⟨three,rest⟩ := pass rest
    obtain ⟨four,_⟩ := pass rest
    simp [members.sound four,opens.sound three,bodies.sound one,two]

/-! The occurrences of two reached algorithms. -/

theorem below_reached (table : Table g d) (here : root ∈ d.nodes) {i : graph.Instance}
    {x : graph.Algorithm} (r : Reached d root (.Body i)) (get : g.bodies.val[i.val]? = some x) :
    Reached d root (.Rows x.opens false) ∧ ∀ e ∈ payload x, Reached d root e.part := by
  have kids := table.read _ (arrived table here r)
  generalize d.children (.Body i) = arcs at kids
  cases kids with
  | @body _ y members get' owns size =>
    rw [get] at get'
    cases get'
    have reach (e : Arc) (mem : e ∈ contents x members) : Reached d root e.part :=
      edge_reached table here r (.body get owns size) (by
        simp only [bodyEdges,ite_true,List.mem_append]
        exact .inl mem)
    exact ⟨reach (bare (.Rows x.opens false)) (by simp [contents]),
      fun e mem => reach e (by simp [contents,mem])⟩

/-- The variant and the body parts of a stored algorithm that is no builtin. -/
theorem user_form {i : graph.Instance} {a : Algorithm} (view : View g acc.val word (.body i) (.body a))
    {x : graph.Algorithm} (get : g.bodies.val[i.val]? = some x) (user : written g (.Body i) ≠ none) :
    (∃ s ps os ds es v, a = .mk s ps os ds es (stamp x) ∧
        (∀ n r b, x.kind ≠ .Alias n r b) ∧ x.kind ≠ .Family ∧ (∀ c, x.kind ≠ .Native c) ∧
        g.patterns.val[x.parameters.val]? = some v ∧ Parameters g word v.val ps ∧
          View g acc.val word (.bundle x.output) (.rows es)) ∨
      (∃ s os bs, a = .conditional s os bs (stamp x) ∧ x.kind = .Family ∧
        View g acc.val word (.arms x.arms.val) (.arms bs)) ∨
      ∃ s os ds e n r b, a = .alias s os ds e (stamp x) r ∧ x.kind = .Alias n r b ∧
        View g acc.val word (.node n) (.expr e) := by
  cases view with
  | native whole kind =>
    rw [whole.stored] at get
    cases get
    exact (user (by simp [Admit.Walk.written,whole.stored,kind])).elim
  | @ordinary _ _ w _ _ _ _ _ _ whole kind pats params _ _ rows =>
    rw [whole.stored] at get
    cases get
    refine .inl ⟨_,_,_,_,_,_,rfl,?_,?_,?_,pats,params,rows⟩ <;> intros <;> intro shape <;>
      simp [HostRules.signed,shape] at kind
  | family whole kind _ _ _ arms =>
    rw [whole.stored] at get
    cases get
    exact .inr (.inl ⟨_,_,_,rfl,kind,arms⟩)
  | «alias» whole kind _ _ row =>
    rw [whole.stored] at get
    cases get
    exact .inr (.inr ⟨_,_,_,_,_,_,_,rfl,kind,row⟩)

theorem compared (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    (printed : P → Printed) {i j : graph.Instance} {x y : graph.Algorithm} {a b : Algorithm}
    (r : Reached d root (.Body i)) (r' : Reached d root (.Body j))
    (get : g.bodies.val[i.val]? = some x) (get' : g.bodies.val[j.val]? = some y)
    (one : View g acc.val word (.body i) (.body a)) (two : View g acc.val word (.body j) (.body b))
    (user : written g (.Body i) ≠ none) (user' : written g (.Body j) ≠ none) :
    Compared P (occurrence lab i x) (occurrence lab j y) (level a) (level b) := by
  obtain ⟨x',same,_,opens,props,_⟩ := parts one
  rw [get] at same
  cases same
  obtain ⟨y',same,_,opens',props',_⟩ := parts two
  rw [get'] at same
  cases same
  obtain ⟨left,pay⟩ := below_reached table here r get
  obtain ⟨right,pay'⟩ := below_reached table here r' get'
  have lists : Mirror P (lab 1#usize x.opens = lab 1#usize y.opens)
      (writtenExprListsAgree a.opens b.opens = true) :=
    (labelled table here t faithful names plain (.rows a.opens) x.opens y.opens b.opens ⟨_,left⟩
      ⟨_,right⟩ opens opens').trans (exprs_agree printed)
  have members : Mirror P (lab 3#usize i = lab 3#usize j)
      (declarationMemberListsAgree a.props b.props = true) :=
    (Mirror.exact (members_label t faithful names r r' get get' props props')).trans
      (members_agree printed)
  have stored {i : graph.Instance} {x : graph.Algorithm} (get : g.bodies.val[i.val]? = some x)
      (one : ∀ n r b, x.kind ≠ .Alias n r b) (two : x.kind ≠ .Family) :
      Written.Keys.format lab i x = .rows (lab 2#usize x.parameters) (lab 1#usize x.output) := by
    unfold Written.Keys.format
    cases kind : x.kind with
    | Family => exact (two kind).elim
    | «Alias» n r b => exact (one n r b kind).elim
    | _ => rfl
  have rows_edges {x : graph.Algorithm} (one : ∀ n r b, x.kind ≠ .Alias n r b)
      (two : x.kind ≠ .Family) : payload x = [bare (.Rows x.output false),bare (.Patterns x.parameters)] := by
    unfold payload
    cases kind : x.kind with
    | Family => exact (two kind).elim
    | «Alias» n r b => exact (one n r b kind).elim
    | _ => rfl
  have family {i : graph.Instance} {x : graph.Algorithm} (kind : x.kind = .Family) :
      Written.Keys.format lab i x = .family (lab 4#usize i) := by simp [Written.Keys.format,kind]
  have link {i : graph.Instance} {x : graph.Algorithm} {n : graph.Node} {r b : Bool}
      (kind : x.kind = .Alias n r b) :
      Written.Keys.format lab i x = .link (lab 0#usize n) r := by simp [Written.Keys.format,kind]
  rcases user_form one get user with ⟨s,ps,os,ds,es,v,rfl,none',none'',_,pats,params,rows⟩|
      ⟨s,os,bs,rfl,kind,arms⟩|⟨s,os,ds,e,n,ref,bare',rfl,kind,row⟩ <;>
    rcases user_form two get' user' with ⟨s',ps',os',ds',es',v',rfl,none₁,none₂,_,pats',params',rows'⟩|
      ⟨s',os',bs',rfl,kind',arms'⟩|⟨s',os',ds',e',n',ref',bare₂,rfl,kind',row'⟩
  · refine ⟨?_,?_,members,lists,?_⟩
    · simp only [occurrence,stored get none' none'',level]
      exact .rows
    · simp only [occurrence,stored get' none₁ none₂,level]
      exact .rows
    · simp only [occurrence,stored get none' none'',stored get' none₁ none₂,level,Bodies]
      rw [rows_edges none' none''] at pay
      rw [rows_edges none₁ none₂] at pay'
      have out := pay _ List.mem_cons_self
      have out' := pay' _ List.mem_cons_self
      have heads := pay _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have heads' := pay' _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨Mirror.trans (.exact ?_) (parameters_agree printed),
        (labelled table here t faithful names plain (.rows es) x.output y.output es' ⟨_,out⟩
          ⟨_,out'⟩ rows rows').trans (exprs_agree printed)⟩
      rw [group_label t faithful heads heads' pats pats']
      exact parameters_same table here t faithful names params params'
        (grouped table here heads pats) (grouped table here heads' pats')
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,stored get none' none'',family kind',level,Bodies]
    · exact .rows
    · exact .family
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,stored get none' none'',link kind',level,Bodies]
    · exact .rows
    · exact .link
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,stored get' none₁ none₂,family kind,level,Bodies]
    · exact .family
    · exact .rows
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,family kind,family kind',level,Bodies]
    · exact .family
    · exact .family
    · exact (arms_label table here t faithful names plain r r' get get' kind kind' arms arms').trans
        (clauses_agree printed)
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,link kind',family kind,level,Bodies]
    · exact .family
    · exact .link
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,stored get' none₁ none₂,link kind,level,Bodies]
    · exact .link
    · exact .rows
  · refine ⟨?_,?_,members,lists,?_⟩ <;>
      simp only [occurrence,link kind,family kind',level,Bodies]
    · exact .link
    · exact .family
  · have target := pay (rowEdge n) (by simp [payload,kind])
    have target' := pay' (rowEdge n') (by simp [payload,kind'])
    refine ⟨?_,?_,members,lists,?_⟩ <;> simp only [occurrence,link kind,link kind',level,Bodies]
    · exact .link
    · exact .link
    · exact (labelled table here t faithful names plain (.expr e) n n' e' target target' row
        row').trans (expr_agree printed)

end RustM4.HostTree
