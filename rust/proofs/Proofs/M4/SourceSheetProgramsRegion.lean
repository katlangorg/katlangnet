import Proofs.M4.SourceSheetProgramsPatch
import Proofs.M4.SourceSheetProgramsCovered

/-! The closed list of parts below the root of a presented worksheet and
its price. It is linear in the written parameters and arguments. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural

variable {t : Text} {g : graph.Graph} {a : Analysis} {c : Part → List Arc}
  {Q : graph.Instance → Prop} {m : graph.Member} {n : graph.Node}

/-- The price of the root of a worksheet. -/
def price : syntax.Worksheet → Nat
  | .Literal _ => 30
  | .Application w => 30 + 2 * w.parameters.val.length + 8 * w.arguments.val.length

private theorem flat_has (w : Wired a.program c) {x k} (read : a.program.nodes.val[n.val]? = some x)
    (flat : Flat x.term) : Has a.program c Q (.Expr n) k 1 := by
  refine w.leaf read fun xs eq => ?_
  generalize x.term = y at flat eq
  cases flat <;> cases Option.some.inj eq <;> rfl

private theorem empty_row (w : Wired a.program c) {r b k} (row : Bundle a.program r []) :
    Has a.program c Q (.Rows r b) (k+1) 1 := by
  obtain ⟨v,read,nil⟩ := row
  exact (w.rows (a := 0) (k := k) read (by simp [nil])).mono le_rfl (by simp [nil])

private theorem target_has (w : Wired a.program c) {k} (x : Target a m n) :
    Has a.program c Q (.Expr n) k 1 := by
  obtain ⟨_,y,_,_,read,form,_⟩ := x
  exact flat_has w read (by rw [form]; exact .read _)

private theorem expr_has (w : Wired a.program c) {role e} (x : Expr t g a m role n e) :
    Has a.program c Q (.Expr n) 2 5 := by
  obtain ⟨y,read,_,leaf⟩ := x
  generalize form : y.term = f at leaf
  generalize e.term = e' at leaf
  cases leaf with
  | constant atom => exact (flat_has w read (by rw [form]; exact flat_atom atom)).mono le_rfl (by omega)
  | read =>
    refine (w.leaf (k := 2) read fun xs eq => ?_).mono le_rfl (by omega)
    rw [form] at eq ⊢
    cases Option.some.inj eq
    rfl
  | nested callee row => exact w.call read form (target_has w callee) (empty_row w row)

private theorem supply_has (w : Wired a.program c) {e} (x : Supply t g a m n e) :
    Has a.program c Q (.Expr n) 3 7 := by
  unfold Supply at x
  split at x
  · obtain ⟨y,_,_,read,form,below⟩ := x
    exact w.spread read form (expr_has w below)
  exact (expr_has w x).mono (by omega) (by omega)

private theorem supplies_has (w : Wired a.program c) {ns es}
    (x : List.Forall₂ (Supply t g a m) ns es) :
    ∀ n ∈ ns, Has a.program c Q (.Expr n) 3 7 := by
  induction x with
  | nil => simp
  | cons head _ ih =>
    intro n hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact supply_has w head
    · exact ih n later

/-- The modest heads of a worksheet, the root head included. -/
theorem modest_binders {ps ws} (keys : Words.Identifies g.names)
    (valid : ∀ q ∈ ws, NameAt t q.name) (once : (names t ws).Nodup) (few : collectors ws ≤ 1)
    (x : List.Forall₂ (Binder t g) ps ws) : Modest ps := by
  have caps : List.Forall₂ (fun (b : graph.Capture) (q : syntax.Parameter) =>
      Word t g b.name q.name ∧ b.mode = (if q.collecting then .Collecting else .Normal))
      (ps.filterMap HeadRules.capture) ws := by
    clear valid once few
    induction x with
    | nil => exact .nil
    | cons head _ ih =>
      obtain ⟨b,kind,_,word,mode⟩ := head
      simp only [List.filterMap_cons,HeadRules.capture,kind]
      exact .cons ⟨word,mode⟩ ih
  refine ⟨?_,?_,?_⟩
  · clear caps valid once few
    induction x with
    | nil => simp
    | cons head _ ih =>
      intro p hit
      rcases List.mem_cons.mp hit with rfl|later
      · obtain ⟨b,kind,_,_,mode⟩ := head
        exact ⟨b,kind,by rw [mode]; split <;> exact nofun⟩
      exact ih p later
  · have same : ((ps.filterMap HeadRules.capture).filter fun b => HeadRules.collects b.mode).length =
        collectors ws := by
      clear x valid once few
      generalize ps.filterMap HeadRules.capture = bs at caps
      unfold collectors
      induction caps with
      | nil => rfl
      | @cons b q bs ws head _ ih =>
        have eq : HeadRules.collects b.mode = q.collecting := by
          rw [head.2]; cases q.collecting <;> rfl
        simp only [List.filter_cons,eq]
        cases q.collecting <;> simp [ih]
    rw [same]
    exact few
  · clear x few
    generalize ps.filterMap HeadRules.capture = bs at caps
    induction caps with
    | nil => simp
    | @cons b q bs ws head rest ih =>
      rw [List.map_cons,List.nodup_cons]
      rw [names,List.map_cons,List.nodup_cons] at once
      refine ⟨fun bad => once.1 ?_,ih (fun q h => valid q (List.mem_cons_of_mem _ h)) once.2⟩
      obtain ⟨b',mem,eq⟩ := List.mem_map.mp bad
      have partner : ∃ q' ∈ ws, Word t g b'.name q'.name := by
        clear ih once bad valid eq
        induction rest with
        | nil => cases mem
        | cons one _ more =>
          rcases List.mem_cons.mp mem with rfl|later
          · exact ⟨_,List.mem_cons_self ..,one.1⟩
          obtain ⟨q',at_,word⟩ := more later
          exact ⟨q',List.mem_cons_of_mem _ at_,word⟩
      obtain ⟨q',at_,word⟩ := partner
      have texts := (Word.equal keys word head.1 (valid q' (List.mem_cons_of_mem _ at_))
        (valid q (List.mem_cons_self ..))).mp eq
      exact List.mem_map.mpr ⟨q',at_,texts⟩

/-- The closed list of parts below the root. -/
theorem presented_has {w} (wired : Wired a.program c) (x : Presents t g a w)
    (root : a.root = some 0#usize)
    (blank : ∃ u, a.program.patterns.val[0]? = some u ∧ u.val = [])
    (kind : ∀ y, a.program.bodies.val[(0#usize : Usize).val]? = some y → y.kind = .Inferred)
    (main : Q 0#usize)
    (clause : ∀ y m p, a.program.bodies.val[(0#usize : Usize).val]? = some y → m ∈ y.properties.val →
      a.program.members.val[m.val]? = some p → Q p.body) :
    Has a.program c Q (.Body 0#usize) 7 (price w) := by
  obtain ⟨_,id,y,ps,row,rootAt,body,_,opens,params,none_,⟨out,outAt,single⟩,content⟩ := x
  cases Option.some.inj (rootAt.symm.trans root)
  obtain ⟨u,zero,nil⟩ := blank
  have empty : ∀ k, Has a.program c Q (.Patterns 0#usize) (k+1) 1 := fun k =>
    (wired.patterns (a := 0) (k := k) (v := u) (by simpa using zero) (by simp [nil])).mono le_rfl
      (by simp [nil])
  have top : Has a.program c Q (.Patterns y.parameters) 6 1 :=
    (wired.patterns (a := 0) (k := 5) params (by simp [none_])).mono le_rfl (by simp [none_])
  have form : payload y = [bare (.Rows y.output false),bare (.Patterns y.parameters)] := by
    simp [payload,kind y body]
  have under : ∀ {k}, Has a.program c Q (.Expr row) 5 k → Has a.program c Q (.Rows y.output false) 6
      (k+2) := fun {k} one =>
    (wired.rows outAt (a := k) (by rw [single]; intro n hit; cases List.mem_singleton.mp hit
                                   exact one)).mono le_rfl (by rw [single]; simp; omega)
  cases w with
  | Literal v =>
    obtain ⟨props,z,read,atom⟩ := content
    exact (wired.body (m := 0) body main form (by simp [props]) (by simp [props])
      (empty_row wired opens) (under (flat_has wired read (flat_atom atom))) top).mono le_rfl
      (by simp [price])
  | Application w =>
    obtain ⟨m',members,p',proc,params',item,call,callee,args,nodes,member,bodyAt,_,_,_,sort,
      _,_,props,opens',_,head,binders,⟨outs,outsAt,one⟩,expr,rowAt,_,term,target,argsAt,each⟩ := content
    have size := each.length_eq
    have heads := binders.length_eq
    have rows : Has a.program c Q (.Rows args false) 4 (1 + 8 * w.arguments.val.length) := by
      rw [← size]
      exact wired.rows argsAt (supplies_has wired each)
    have called : Has a.program c Q (.Expr row) 5 (3 + 1 + (1 + 8 * w.arguments.val.length)) :=
      wired.call rowAt term (target_has wired target) rows
    have inner : Has a.program c Q (.Rows proc.output false) 5 7 :=
      (wired.rows outsAt (k := 4) (a := 5) (by
        rw [one]; intro n hit; cases List.mem_singleton.mp hit
        exact (expr_has wired expr).mono (by omega) le_rfl)).mono le_rfl (by rw [one]; simp)
    have formals : Has a.program c Q (.Patterns proc.parameters) 5
        (1 + 2 * w.parameters.val.length) := by
      rw [← heads]
      refine wired.patterns head fun q hit => ?_
      obtain ⟨b,bind⟩ : ∃ b, q.kind = .Bind b := by
        clear heads head
        generalize params'.val = qs at hit binders
        generalize w.parameters.val = ws at binders
        induction binders with
        | nil => simp at hit
        | cons one _ ih =>
          rcases List.mem_cons.mp hit with rfl|later
          · obtain ⟨b,bind,_⟩ := one; exact ⟨b,bind⟩
          exact ih later
      simp only [subgroup,bind,bare]
      exact empty _
    have clauseHas : Has a.program c Q (.Body p'.body) 6 (14 + 2 * w.parameters.val.length) :=
      (wired.body (k := 5) (m := 0) bodyAt
        (clause y m' p' body (by rw [members]; exact List.mem_singleton_self _) member)
        (by simp [payload,sort]) (by simp [props]) (by simp [props]) (empty_row wired opens') inner
        formals).mono le_rfl (by omega)
    refine (wired.body (k := 6) (m := 14 + 2 * w.parameters.val.length) body main form
      (by simp [members]) (fun q hit p read => ?_)
      (empty_row wired opens) (under called) top).mono le_rfl ?_
    · rw [members] at hit
      cases List.mem_singleton.mp hit
      cases Option.some.inj (read.symm.trans member)
      exact clauseHas
    · simp only [price]
      omega

end RustM4.Sheet.SourceSheetPrograms
