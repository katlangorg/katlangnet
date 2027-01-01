import Proofs.M4.SourceFinalSurveyDefs
import Proofs.M4.SourceRunsChecks

/-! A counterexample on the returned graph. Run the existing kernel
interpreter on the source bytes and transfer all calls through its
correspondence theorems. Only the mismatch of the first role is needed.
The argument is independent of the choice of inputs, even when the
inputs satisfy every query. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel SourceRuns

private def bytes := [65, 61, 105, 102]

private noncomputable def callable (u : KernelRuns.signature.Use) : Bool :=
  @KernelRuns.signature.Use.rec (fun _ => Bool) (fun role _ _ _ _ _ _ _ =>
    @KernelRuns.signature.Role.rec (fun _ => Bool) true false (fun _ => false) role) u

private noncomputable def plain (e : KernelRuns.graph.Expression) : Bool :=
  @KernelRuns.graph.Expression.rec (fun _ => Bool) (fun term _ _ =>
    @KernelRuns.graph.Term.rec (fun _ => Bool) (fun _ => false) (fun _ _ => false)
      (fun _ => false) false (fun _ => true) (fun _ => false) false (fun _ _ _ => false)
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
      (fun _ _ _ => false) (fun _ _ => false) term) e

private noncomputable def lone (l : KernelRuns.scope.Level) : Option Nat :=
  @KernelRuns.scope.Level.rec (fun _ => Option Nat) (fun _ _ _ _ _ _ _ how _ written _ _ _ => do
    let x ← how
    guard (@KernelRuns.scope.Ingress.rec (fun _ => Bool) false false false (fun _ => true)
      (fun _ _ => false) (fun _ => false) (fun _ => false) x)
    guard (written.len == 1)
    let row ← written.get 0
    some (@KernelRuns.scope.Row.rec (fun _ => Nat) (fun n _ _ => n) row)) l

private noncomputable def aliasOutput (a : KernelRuns.graph.Algorithm) : Option Nat :=
  @KernelRuns.graph.Algorithm.rec (fun _ => Option Nat) (fun _ _ _ _ _ kind _ _ _ _ out _ ass => do
    guard (@KernelRuns.graph.Definition.rec (fun _ => Bool) false false false false
      (fun _ _ _ => true) (fun _ => false) kind)
    guard ass.isNone
    some out) a

private noncomputable def openAt (ids : Vect Nat)
    (bs : Vect KernelRuns.graph.Algorithm) (i : Nat) : Option Unit := do
  let id ← ids.get i
  let b ← bs.get id
  guard (@KernelRuns.graph.Algorithm.rec (fun _ => Bool) (fun _ _ _ _ _ kind _ _ _ _ _ _ _ =>
    @KernelRuns.graph.Definition.rec (fun _ => Bool) true false false true
      (fun _ _ _ => true) (fun _ => true) kind) b)

private noncomputable def allOpen (ids : Vect Nat) (bs : Vect KernelRuns.graph.Algorithm) : Bool :=
  (List.range ids.len).all fun i => (openAt ids bs i).isSome

private noncomputable def mismatch (a : KernelRuns.Analysis) : Option Unit :=
  @KernelRuns.Analysis.rec (fun _ => Option Unit) (fun _ _ _ _ g _ _ _ s f _ t c _ _ _ _ _ r _ => do
    guard (@KernelRuns.rewrite.Rewrites.rec (fun _ => Bool) (fun _ b _ _ _ _ _ _ _ _ => b) r)
    guard (@KernelRuns.structure.Facts.rec (fun _ => Nat) (fun _ _ _ _ _ _ _ recovered _ _ _ =>
      @KernelRuns.scope.Index.rec _ (fun _ => Nat) (fun _ v => v.len) recovered) f == 0)
    let ids := @KernelRuns.scope.Scopes.rec (fun _ => Vect Nat) (fun _ v _ _ _ _ _ _ _ _ _ _ _ => v) s
    let bodies := @KernelRuns.graph.Graph.rec (fun _ => Vect KernelRuns.graph.Algorithm)
      (fun _ _ _ _ _ _ _ bs _ => bs) g
    guard (allOpen ids bodies)
    let y := @KernelRuns.signature.Selection.rec (fun _ => KernelRuns.signature.System)
      (fun _ y _ _ _ _ _ _ _ _ _ _ _ => y) c
    let eq ← (@KernelRuns.signature.System.rec (fun _ => Vect KernelRuns.signature.Equation)
      (fun _ es _ _ _ _ _ _ => es) y).get 1
    let i := @KernelRuns.signature.Equation.rec (fun _ => Nat) (fun i _ _ _ => i) eq
    let b ← bodies.get i
    let out ← aliasOutput b
    let xs ← (@KernelRuns.graph.Graph.rec (fun _ => Vect (Vect Nat)) (fun _ _ _ _ rs _ _ _ _ => rs) g).get out
    guard (xs.len == 0)
    let l ← (@KernelRuns.scope.Scopes.rec (fun _ => Vect KernelRuns.scope.Level)
      (fun levels _ _ _ _ _ _ _ _ _ _ _ _ => levels) s).get i
    let value ← lone l
    let p ← (@KernelRuns.overlay.Map.rec (fun _ => Vect KernelRuns.overlay.Place) (fun ps _ => ps) t).get value
    let n := @KernelRuns.overlay.Place.rec (fun _ => Nat) (fun _ j _ _ _ _ => j) p
    let e ← (@KernelRuns.graph.Graph.rec (fun _ => Vect KernelRuns.graph.Expression)
      (fun _ _ _ ns _ _ _ _ _ => ns) g).get n
    guard (plain e)
    let u ← (@KernelRuns.signature.System.rec (fun _ => Vect KernelRuns.signature.Use)
      (fun _ _ _ us _ _ _ _ => us) y).get n
    guard (callable u)) a

private noncomputable def runCase (text : Vect Nat) : Option Unit := do
  let d ← KernelRuns.parser.parse text 1000 .Native
  guard (@KernelRuns.raw.Document.rec (fun _ => Bool) (fun _ _ _ root _ _ _ => root.isSome) d)
  let l ← KernelRuns.acquire text d .Native Vect.empty policy' none
  let (a, _, root) ← KernelRuns.begin l
  let b ← KernelRuns.resolve a root
  let _ ← KernelRuns.with_modules text 1000 .Native Vect.empty policy' none
  mismatch b

private theorem ran : runCase (Vect.of bytes) = some () := by by_running

/-- A member alias whose original single written row has a bare name. Its
output is empty after rewriting, while its recorded use is callable. -/
def AliasRow (a : Analysis) (k : signature.Key) : Prop :=
  a.facts.recovered.entries.val = [] ∧
  ∃ (eq : signature.Equation) (b : graph.Algorithm) (l : scope.Level)
    (r : scope.Row) (p : overlay.Place) (e : graph.Expression) (u : signature.Use),
    a.selection.system.equations.val[k.val]? = some eq ∧
    a.program.bodies.val[eq.owner.val]? = some b ∧
    (∃ n ref runtime, b.kind = .Alias n ref runtime) ∧ b.assignment = none ∧
    Ownership.containsRows a.program b.output [] ∧
    a.scopes.levels.val[eq.owner.val]? = some l ∧
    (∃ m, l.ingress = some (.Member m)) ∧ l.written.val = [r] ∧
    a.map.places.val[r.value.val]? = some p ∧
    a.program.nodes.val[p.detected.val]? = some e ∧ Roles.bare e.term = true ∧
    a.selection.system.uses.val[p.detected.val]? = some u ∧ u.role = .Callable

theorem AliasRow.impossible {a : Analysis} {k : signature.Key} (h : AliasRow a k) (m : Roles.Inputs) :
    ¬ Completion.Survey a.selection a.program ⟨a.scopes,a.facts,a.map⟩ m := by
  obtain ⟨empty,eq,b,l,r,p,e,u,atEq,body,_,ordinary,⟨rows,atRows,nil⟩,level,
    ⟨i,member⟩,one,place,node,bare,usage,role⟩ := h
  intro survey
  obtain ⟨b',l',_,body',level',_,ordered,_⟩ := survey k eq atEq
  cases Option.some.inj (body.symm.trans body')
  cases Option.some.inj (level.symm.trans level')
  obtain ⟨out,xs,⟨v,read,same⟩,uses,_,roles⟩ := ordered ordinary empty
  cases Option.some.inj (atRows.symm.trans read)
  rw [← same,nil,one] at uses
  cases uses with
  | @next _ _ _ _ q d source _ here walk more =>
    cases Option.some.inj (place.symm.trans source)
    cases Option.some.inj (node.symm.trans here)
    cases walk with
    | visit =>
      obtain ⟨w,stored,mode,_⟩ := roles (p.detected, Roles.row a.program
        ⟨a.scopes,a.facts,a.map⟩ eq.owner l [] p.detected e.term) (by simp)
      cases Option.some.inj (usage.symm.trans stored)
      simp [role,Roles.row,bare,member] at mode

private theorem at_copy {α β} {R : α → β → Prop} {v : Vect α} {xs : alloc.vec.Vec β}
    (h : Vec R v xs) {i x} (get : v.get i = some x) :
    ∃ y, xs.val[i]? = some y ∧ R x y := by
  have item := Lists.get h i
  rw [get] at item
  generalize xs.val[i]? = o at item ⊢
  cases item with
  | some _ y same => exact ⟨y,rfl,same⟩

private theorem role_ok {x y} (h : KernelRuns.signature.Use.same x y)
    (ok : callable x = true) : y.role = .Callable := by
  induction h using KernelRuns.signature.Use.same.rec
  rename_i a b r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  induction r using KernelRuns.signature.Role.same.rec <;> first | rfl | cases ok

private theorem term_ok {x y} (h : KernelRuns.graph.Expression.same x y)
    (ok : plain x = true) : Roles.bare y.term = true := by
  induction h using KernelRuns.graph.Expression.same.rec
  rename_i a b r _ _ _ _ _ _
  induction r using KernelRuns.graph.Term.same.rec <;> first | rfl | cases ok

private theorem alias_ok {x y out} (h : KernelRuns.graph.Algorithm.same x y)
    (ok : aliasOutput x = some out) :
    (∃ n ref runtime, y.kind = .Alias n ref runtime) ∧ y.assignment = none ∧ y.output.val = out := by
  induction h using KernelRuns.graph.Algorithm.same.rec
  rename_i kind k same _ _ _ _ _ _ _ _ _ _ _ _ z o addr _ _ _ _ _ ass
  induction same using KernelRuns.graph.Definition.same.rec <;> try cases ok
  cases ass with
  | none => cases ok; exact ⟨⟨_,_,_,rfl⟩,rfl,addr⟩
  | some => cases ok

private theorem row_ok {x y value} (h : KernelRuns.scope.Level.same x y)
    (ok : lone x = some value) :
    (∃ i,y.ingress = some (.Member i)) ∧ ∃ r, y.written.val = [r] ∧ r.value.val = value := by
  induction h using KernelRuns.scope.Level.same.rec
  rename_i how ing which _ _ _ w v same _ _ _ _ _ _ _ _ _
  cases which with
  | none => cases ok
  | some _ _ rel =>
    induction rel using KernelRuns.scope.Ingress.same.rec <;> try cases ok
    simp [lone,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨len,row,get,rfl⟩ := ok
    obtain ⟨r,atR,matchR⟩ := at_copy same get
    have length : v.val.length = 1 := (Lists.length same).trans len
    obtain ⟨q,one⟩ := List.length_eq_one_iff.mp length
    rw [one] at atR
    cases Option.some.inj atR
    refine ⟨⟨_,rfl⟩,_,one,?_⟩
    induction matchR using KernelRuns.scope.Row.same.rec
    assumption

private theorem g_fields {x y} (h : KernelRuns.Analysis.same x y) :
    KernelRuns.graph.Graph.same x.5 y.program ∧
    KernelRuns.scope.Scopes.same x.9 y.scopes ∧
    KernelRuns.structure.Facts.same x.10 y.facts ∧
    KernelRuns.overlay.Map.same x.12 y.map ∧
    KernelRuns.signature.Selection.same x.13 y.selection ∧
    KernelRuns.rewrite.Rewrites.same x.19 y.rewrites := by
  induction h using KernelRuns.Analysis.same.rec
  exact ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩

private theorem sys_fields {x y} (h : KernelRuns.signature.Selection.same x y) :
    KernelRuns.signature.System.same x.2 y.system := by
  induction h using KernelRuns.signature.Selection.same.rec
  assumption

private theorem active_fields {x y} (h : KernelRuns.rewrite.Rewrites.same x y) :
    x.2 = y.complete := by
  induction h using KernelRuns.rewrite.Rewrites.same.rec
  assumption

private theorem recovery_fields {x y} (h : KernelRuns.structure.Facts.same x y) :
    KernelRuns.scope.Index.same _ _ Num x.8 y.recovered := by
  induction h using KernelRuns.structure.Facts.same.rec
  assumption

private theorem entries_fields {x y} (h : KernelRuns.scope.Index.same Nat graph.Member Num x y) :
    Vec Num x.2 y.entries := by
  induction h using KernelRuns.scope.Index.same.rec
  assumption

private theorem equations_fields {x y} (h : KernelRuns.signature.System.same x y) :
    Vec KernelRuns.signature.Equation.same x.2 y.equations ∧
    Vec KernelRuns.signature.Use.same x.4 y.uses := by
  induction h using KernelRuns.signature.System.same.rec
  exact ⟨by assumption,by assumption⟩

private theorem bodies_fields {x y} (h : KernelRuns.graph.Graph.same x y) :
    Vec KernelRuns.graph.Algorithm.same x.8 y.bodies ∧
    Vec (Vec Num) x.5 y.rows ∧
    Vec KernelRuns.graph.Expression.same x.4 y.nodes := by
  induction h using KernelRuns.graph.Graph.same.rec
  exact ⟨by assumption,by assumption,by assumption⟩

private theorem levels_fields {x y} (h : KernelRuns.scope.Scopes.same x y) :
    Vec KernelRuns.scope.Level.same x.1 y.levels ∧ Vec Num x.2 y.order := by
  induction h using KernelRuns.scope.Scopes.same.rec
  exact ⟨by assumption,by assumption⟩

private theorem places_fields {x y} (h : KernelRuns.overlay.Map.same x y) :
    Vec KernelRuns.overlay.Place.same x.1 y.places := by
  induction h using KernelRuns.overlay.Map.same.rec
  assumption

private theorem written_ok {a : Analysis} {ids bs}
    (order : Vec Num ids a.scopes.order) (bodies : Vec KernelRuns.graph.Algorithm.same bs a.program.bodies)
    (ok : allOpen ids bs = true) (m : Roles.Inputs) :
    Completion.WrittenSurvey a.selection a.program ⟨a.scopes,a.facts,a.map⟩ m := by
  intro id b l atB closed _ listed
  obtain ⟨i,get⟩ := List.getElem?_of_mem listed
  have bound : i < ids.len := (Lists.length order) ▸ (List.getElem?_eq_some_iff.mp get).choose
  have seen := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp seen
  simp [openAt,guard,Option.bind_eq_some_iff] at read
  obtain ⟨n,index,b',body,kind⟩ := read
  obtain ⟨id',atId,relId⟩ := at_copy order index
  cases Option.some.inj (get.symm.trans atId)
  have addr : id.val = n := relId
  rw [← addr] at body
  obtain ⟨_,atB',rel⟩ := at_copy bodies body
  cases Option.some.inj (atB.symm.trans atB')
  induction rel using KernelRuns.graph.Algorithm.same.rec
  rename_i kind' k same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  induction same using KernelRuns.graph.Definition.same.rec <;> cases kind <;> cases closed

private theorem mismatch_ok {a' : KernelRuns.Analysis} {a : Analysis} (h : KernelRuns.Analysis.same a' a)
    (ok : mismatch a' = some ()) : a.rewrites.complete = true ∧ AliasRow a 1#usize ∧
      ∀ m, Completion.WrittenSurvey a.selection a.program ⟨a.scopes,a.facts,a.map⟩ m := by
  simp [mismatch,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨done,empty,all,eq',eqAt,b',bodyAt,out,aliasAt,xs',outAt,len,l',levelAt,value,written,
    p',placeAt,e',nodeAt,isRead,u',usageAt,isCall⟩ := ok
  obtain ⟨g,s,f,t,c,r⟩ := g_fields h
  have sys := sys_fields c
  have active := active_fields r
  have recovery := recovery_fields f
  have entries := entries_fields recovery
  obtain ⟨equations,uses⟩ := equations_fields sys
  obtain ⟨bodies,rows,nodes⟩ := bodies_fields g
  obtain ⟨levels,order⟩ := levels_fields s
  have places := places_fields t
  obtain ⟨eq,readEq,relEq⟩ := at_copy equations eqAt
  have owner : eq.owner.val = eq'.1 := by
    cases relEq using KernelRuns.signature.Equation.same.rec; assumption
  rw [← owner] at bodyAt levelAt
  obtain ⟨b,body,relBody⟩ := at_copy bodies bodyAt
  obtain ⟨isAlias,unassigned,rfl⟩ := alias_ok relBody aliasAt
  obtain ⟨xs,readOut,relOut⟩ := at_copy rows outAt
  obtain ⟨l,level,relLevel⟩ := at_copy levels levelAt
  obtain ⟨member,row,one,rfl⟩ := row_ok relLevel written
  obtain ⟨p,place,relPlace⟩ := at_copy places placeAt
  have detected : p.detected.val = p'.2 := by
    cases relPlace using KernelRuns.overlay.Place.same.rec; assumption
  rw [← detected] at nodeAt usageAt
  obtain ⟨e,node,relNode⟩ := at_copy nodes nodeAt
  obtain ⟨u,usage,relUse⟩ := at_copy uses usageAt
  exact ⟨active.symm.trans done,⟨List.eq_nil_of_length_eq_zero ((Lists.length entries).trans empty),
    eq,b,l,row,p,e,u,readEq,body,isAlias,unassigned,
    ⟨xs,readOut,List.eq_nil_of_length_eq_zero ((Lists.length relOut).trans len)⟩,
    level,member,one,place,node,term_ok relNode isRead,usage,role_ok relUse isCall⟩,written_ok order bodies all⟩

private theorem parsed_root {x y} (h : KernelRuns.raw.Document.same x y) (root : x.4 ≠ none) :
    y.root ≠ none := by
  induction h using KernelRuns.raw.Document.same.rec
  rename_i a b r _ _ _ _ _ _ _ _ _
  cases r <;> simp_all only [ne_eq,not_true_eq_false,reduceCtorEq,not_false_eq_true]

/-- The selected graph in the run of `A=if`, including all the hypotheses
of the rooted driver. The equation key is 1, just after the root's. -/
theorem alias_run :
    ∃ t, ∃ ops : Slice prelude.Operation, ∃ d l a first original root staged,
      t.val = RustM2.Encoding.units "A=if" ∧
      ops.val = [] ∧ CallerTables.Fits ops none ∧ ¬ Loading.Over t none ∧
      parser.parse t 1000#usize .Native = .ok d ∧ d.root ≠ none ∧
      acquire t d .Native ops ⟨1073741824#usize,none⟩ none = .ok l ∧
      with_modules t 1000#usize .Native ops ⟨1073741824#usize,none⟩ none = .ok a ∧
      EntryChecks l ⟨1073741824#usize,none⟩ none ∧
      katlang_kernel.begin l = .ok (first,original,root) ∧
      resolve first root = .ok staged ∧ a.selection = staged.selection ∧
      Applied.Resolution first staged ∧ root = l.root ∧ staged.rewrites.complete = true ∧
      AliasRow staged 1#usize ∧
      ∀ m, Completion.WrittenSurvey staged.selection staged.program
        ⟨staged.scopes,staged.facts,staged.map⟩ m := by
  have ok := ran
  simp [runCase,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d',parse,rooted,l',acquired,x',old',root',entry,b',next,⟨a',call⟩,bad⟩ := ok
  obtain ⟨t,text,units⟩ := submitted (s := "A=if") (l := bytes) (by rfl) (by decide)
  obtain ⟨ops,empty,opsRel⟩ := operations
  obtain ⟨d,read,doc⟩ := KernelRuns.parser.parse.same _ _ units _ 1000#usize rfl _ _ .Native _ parse
  obtain ⟨l,load,loaded⟩ := KernelRuns.acquire.same _ _ units _ _ doc _ _ .Native _ _ opsRel
    _ _ policy_same _ _ .none _ acquired
  obtain ⟨_,start,firstRel⟩ := KernelRuns.begin.same _ _ loaded _ entry
  cases firstRel with
  | mk _ first same _ _ rest =>
    cases rest with
    | mk _ old _ _ root address =>
      obtain ⟨b,step,rel⟩ := KernelRuns.resolve.same _ _ same _ _ address _ next
      obtain ⟨done,row⟩ := mismatch_ok rel bad
      obtain ⟨a,actual,_⟩ := KernelRuns.with_modules.same _ _ units _ 1000#usize rfl _ _ .Native
        _ _ opsRel _ _ policy_same _ _ .none _ call
      have fit : CallerTables.Fits ops none := by simp [CallerTables.Fits,CallerTables.resources,empty]
      have legal : ¬ Loading.Over t none := by simp [Loading.Over]
      obtain ⟨_,_,_,_,_,_,get,take,beginAt,solve,sel,rewrites,_,_,_,_,_,trace⟩ :=
        Applied.receipt actual legal
      cases Result.ok_injective (get.symm.trans read)
      cases Result.ok_injective (take.symm.trans load)
      obtain ⟨rfl,pair⟩ := Prod.mk.inj (Result.ok_injective (beginAt.symm.trans start))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      cases Result.ok_injective (solve.symm.trans step)
      exact ⟨t,ops,d,l,a,_,_,_,_,text,empty,fit,legal,read,parsed_root doc rooted,load,actual,
        checks read fit load actual (by rw [rewrites]; exact done),start,step,sel,
        (trace done).1,(trace done).2,done,row⟩

/-- No inputs can simultaneously recover the stored role and satisfy the
consumer role computed from the rewritten output. -/
theorem no_source_root_survey : ¬ FromRoot Eager := by
  intro all
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,fit,room,read,root,load,call,check,first,step,sel,trace,same,done,bad⟩ :=
    alias_run
  obtain ⟨m,_,survey⟩ := all _ _ _ _ _ _ fit room _ _ _ _ _ _ _ read root load call check
    first step sel trace same done (fun i => i.val.repr)
    (fun _ _ h => UScalar.eq_of_val_eq (Nat.repr_inj.mp h))
  exact bad.1.impossible m survey

theorem no_source_root_surveys : ¬ FromRoot Both := by
  intro all
  apply no_source_root_survey
  intro t cap profile ops policy inputs fit room d l a first original root staged read rooted
    load call checks start step sel trace same done spell inj
  obtain ⟨m,qs,survey,_⟩ := all _ _ _ _ _ _ fit room _ _ _ _ _ _ _ read rooted load call checks
    start step sel trace same done spell inj
  exact ⟨m,qs,survey⟩

end RustM4.Configured.SourceFinalSurvey
