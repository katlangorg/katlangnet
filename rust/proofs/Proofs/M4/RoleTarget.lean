import Relations.M4.RoleTarget
import Proofs.M4.RoleAt

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {g : graph.Graph} {refs : References} {f : Facts} {n i : graph.Node} {e : graph.Expression}
variable {value : Namespace} {decl choice : Option graph.Member} {pick : Option graph.Node}

theorem stripped (h : Plain g i n e) :
    «structure».plain g i = .ok n ∧ graph.Graph.expr g n = .ok e := by
  unfold «structure».plain
  induction h with
  | @here n x read stop =>
    have get := (Admit.expr_iff g _ _).mpr read
    refine ⟨?_,get⟩
    rw [plain_loop,get,bind_ok]
    cases eq : x.term <;> try rfl
    simp [inner,eq] at stop
  | @grace n x next _ _ read link _ ih =>
    refine ⟨?_,ih.2⟩
    rw [plain_loop,(Admit.expr_iff g _ _).mpr read,bind_ok]
    cases eq : x.term <;> simp [eq,inner] at link
    exact link.symm ▸ ih.1

theorem invocation_read (h : Invoked g f n pick) :
    «structure».order.Facts.invoked f g n = .ok pick := by
  obtain ⟨i,x,path,found⟩ := h
  obtain ⟨strip,expr⟩ := stripped path
  rw [«structure».order.Facts.invoked,strip,bind_ok,expr,bind_ok]
  cases kind : x.term <;> simp only [kind,reaches] at found <;>
    try exact congrArg Result.ok found.symm
  case Call callee _ =>
    obtain ⟨j,y,l,rfl⟩ := found
    obtain ⟨s,w⟩ := stripped l
    simp only [s,bind_ok,w]
    cases y.term
    case Dot _ _ _ a _ => cases a <;> simp [bare]
    all_goals simp [bare]
  case Dot _ _ _ list lex =>
    obtain ⟨r,ref,found⟩ := found
    simp only [reference ref,bind_ok]
    cases way : r.route <;> simp only [way] at found <;> try exact congrArg Result.ok found.symm
    case Declared m =>
      subst found
      cases list <;> simp [core.option.Option.is_some]
    case Extension miss =>
      cases miss with
      | May => exact congrArg Result.ok found.symm
      | Always =>
        obtain ⟨j,y,strip,rfl⟩ := found
        simp [(stripped strip).1]

theorem space_read (h : Space g f n value) :
    «structure».order.Facts.callee_structure f g n = .ok value := by
  obtain ⟨x,r,get,ref,found⟩ := h
  rw [«structure».order.Facts.callee_structure,(Admit.expr_iff g _ _).mpr get,bind_ok]
  cases kind : x.term
  case Dot _ _ _ a _ =>
    cases a with
    | none =>
      simp only [kind] at found
      simp [reference ref,found]
    | some _ =>
      simp only [kind] at found
      simp only [bind_ok,↓reduceIte,reference ref]
      cases way : r.route <;> simp only [way] at found <;>
        try exact congrArg Result.ok found.symm
      obtain ⟨p,t,atM,summary,rfl⟩ := found
      simp [(Admit.property_iff g _ _).mpr atM,Lookup.summary summary]
  all_goals
    simp only [kind] at found
    simp [reference ref,found]

theorem structured (unique : refs.facts.recovered.entries.val = [])
    (h : Space g refs.facts n value) :
    roles.References.structure refs g n = .ok value := by
  have known := space_read h
  obtain ⟨x,r,get,ref,_⟩ := h
  have noLast : roles.References.redeclared refs g n = .ok none := by
    rw [roles.References.redeclared,(Admit.expr_iff g _ _).mpr get,bind_ok]
    cases x.term <;> try rfl
    simp only [reference ref,bind_ok]
    cases r.resolution <;> try rfl
    simp [«structure».Facts.recovered_member,scope.Index.len,unique]
  rw [roles.References.structure,noLast,bind_ok]
  exact known

theorem declaration (unique : refs.facts.recovered.entries.val = [])
    (at' : Space g refs.facts n value) (h : carrier refs.scopes value decl) :
    roles.References.declaration refs g n = .ok decl := by
  rw [roles.References.declaration,structured unique at',bind_ok]
  cases value <;> simp only [carrier] at h <;> try exact congrArg Result.ok h.symm
  obtain ⟨l,level,rfl⟩ := h
  simp [«structure».order.Facts.declaration,scope.Scopes.level,fetch,level]
  cases l.ingress with
  | none => rfl
  | some tag => cases tag <;> rfl

theorem mark (p : Present g refs n) (h : Mark g refs n choice) :
    roles.References.marker_of refs g n = .ok choice := by
  rw [roles.References.marker_of,source p.place,bind_ok]
  unfold Mark at h
  cases fromN : written refs.map n with
  | none => simp [fromN] at h;exact congrArg Result.ok h.symm
  | some raw =>
    simp only [fromN] at h
    obtain ⟨x,r,f,get,read,how,found⟩ := h
    simp only [(Admit.expr_iff g _ _).mpr get,bind_ok,form]
    cases b : bare x.term <;> cases a : r.lowered <;> cases c : member g refs n <;>
      simp only [b,a,c,Option.isNone,Option.isSome,Bool.and_self,
        Bool.and_false,Bool.and_true,Bool.false_eq_true,↓reduceIte] at how
    all_goals
      first
      | obtain ⟨m,_,plain,rfl⟩ := how
        obtain ⟨space,d,atM,atD,flag⟩ := found
        have declared := declaration p.uniqueNames atM atD
        simp only [↓reduceIte,reference read,bind_ok,lookup p,(stripped plain).1,declared,
          core.option.Option.is_none,core.option.Option.is_some,a,c]
        cases d with
        | none => simp [outputMarker] at flag;subst choice;rfl
        | some m =>
          obtain ⟨q,prop,rfl⟩ := flag
          cases flag : q.marker <;> simp [(Admit.property_iff g _ _).mpr prop,flag]
      | have call := invocation_read how
        simp only [↓reduceIte,Bool.false_eq_true,reference read,bind_ok,lookup p,
          core.option.Option.is_none,core.option.Option.is_some,a,c,call]
        cases f with
        | none => simp only at found;subst choice;rfl
        | some i =>
          obtain ⟨space,d,atM,atD,flag⟩ := found
          have declared := declaration p.uniqueNames atM atD
          simp only [declared,bind_ok]
          cases d with
          | none => simp [outputMarker] at flag;subst choice;rfl
          | some m =>
            obtain ⟨q,prop,rfl⟩ := flag
            cases flag : q.marker <;> simp [(Admit.property_iff g _ _).mpr prop,flag]

end RustM4.Roles
