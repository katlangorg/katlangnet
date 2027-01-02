import Proofs.M4.SourceSheetExposureLevels
import Proofs.M4.SourceSheetExposureLimits

/-! Recover the worksheet at the entrance to exposure. The member
and body addresses come from registration, the rows and binding uses
from the completed presentation. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Ownership

variable {t : Text} {p : Parsed} {g : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s r : Analysis} {u : scope.Scopes}

private theorem eager {s u : scope.Scopes} (steps : Settlement.Updates s u) :
    s.regions = u.regions := by
  induction steps with
  | refl => rfl
  | promoted _ _ ih | excluded _ _ ih | flag _ _ ih => exact ih

private theorem prelude {d} (read : parser.parse t lexer.MAX_NOTICES .Native = .ok d)
    (load : acquire t d .Native blank ordinary none = .ok l)
    (stable : Access.Placement.Stable l.program r.program) :
    ∃ z, r.program.bodies.val[l.prelude.owner.val]? = some z ∧ z.assignment = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ :=
    SourceImage.no_table_image read blank_fits load
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,body,_,_,_,whole,_⟩,_⟩ := cat
  obtain ⟨z,get,eq,_⟩ := unchanged stable body whole
  exact ⟨z,get,eq⟩

private theorem board {d} (e : Loads t p d g l x row c) (start : Started l m s)
    (stable : Access.Placement.Stable l.program r.program) (steps : Settlement.Updates r.scopes s.scopes)
    (post : Solved t g l r p.worksheet) (root : r.root = some 0#usize)
    (top : ∃ z, r.program.bodies.val[l.prelude.owner.val]? = some z ∧ z.assignment = none)
    (cover : scope.Scopes.complete r.scopes r.program = .ok u) :
    Board {r with scopes := u} (collecting p.worksheet) (checking p.worksheet) (lookups p.worksheet) := by
  have way := Scene.route (k := Cast.key c 0#usize) e.scene (by rintro d rfl; rfl)
  have last := ((start.placid e.root way e.blank).settled steps).completed cover
  have levels := start.leveled e.root way e.blank
  obtain ⟨order,_,_,keep⟩ := settled_levels steps
  obtain ⟨shape,index⟩ := start.covered e steps stable (root.trans e.root.symm)
    post.grown post.drawn cover
  obtain ⟨_,id,y,_,n,rootAt,at_,_,opens,_,_,out,content⟩ := shape
  have rootAt : r.root = some id := rootAt
  cases Option.some.inj (rootAt.symm.trans root)
  have atY : r.program.bodies.val[(0#usize : Usize).val]? = some y := at_
  have first := stands cover (keep _ _ _ levels.root)
  have main : MainRow {r with scopes := u} y n := by
    obtain ⟨l0,zero,_,gate⟩ := first
    have zero : u.levels.val[0]? = some l0 := by simpa using zero
    exact ⟨(Admit.body_iff ..).mpr atY,post.kind _ atY,opens,out,l0,
      by simp [scope.Scopes.level,fetch,zero],gate⟩
  have ids := (congrArg (fun v => v.val) ((completed cover).1.trans order)).trans levels.order
  have next := fun z hit => stands cover (keep _ _ _ (levels.inner z hit))
  have scene := e.scene
  generalize p.worksheet = ws at scene content ⊢
  cases scene with
  | literal =>
    obtain ⟨props,_,get,atom⟩ := content
    exact .literal main props ids (.atom (Spread.expression get) atom)
  | @call dc w body initial clause =>
    obtain ⟨k,props,prop,proc,_,item,call,callee,args,nodes,member,bodyAt,_,_,_,sort,_,_,
      none_,empty,_,_,_,output,expr,rowAt,_,form,target,argsAt,each⟩ := content
    obtain ⟨y',at',whole,same⟩ := unchanged stable body initial.whole
    cases Option.some.inj (at'.symm.trans atY)
    have key : k = dc.member :=
      (List.cons.inj (props.symm.trans ((congrArg (fun v => v.val) same).trans initial.members))).1
    subst key
    have old : r.program.members.val[dc.member.val]? = some dc.prop := by
      rw [stable.members]; exact clause.member
    cases Option.some.inj (old.symm.trans member)
    obtain ⟨proc',old',plain,_⟩ := unchanged stable clause.body clause.proc.whole
    cases Option.some.inj (old'.symm.trans bodyAt)
    have child := next dc rfl
    have propAt := (Admit.property_iff ..).mpr old
    have application : Piece {r with scopes := u} n (2 + (w.arguments.val.map visits).sum)
        (2 + (w.arguments.val.map checks).sum) :=
      .call (Spread.expression rowAt) form (direct target)
        ⟨nodes,argsAt,rfl⟩ (arguments each)
    obtain ⟨z,above,free⟩ := top
    obtain ⟨l1,hit,back,gate⟩ := child
    refine .application main props ids application ⟨⟨_,propAt,rfl⟩,clause.apart,
      ⟨l1,by simp [scope.Scopes.level,fetch,hit],gate⟩,
      ⟨_,item,(Admit.body_iff ..).mpr old',sort,plain,none_,empty,output,
        inside expr (index rfl).1 propAt⟩,?_⟩
    exact outside atY whole old' plain above free first ⟨l1,hit,back,gate⟩ last.top clause.apart

/-- All immediate preconditions except the remaining numerical budget.
No observation of classification or admission enters the argument. -/
theorem reached (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) (post : Solved t g l r p.worksheet)
    (cover : scope.Scopes.complete r.scopes r.program = .ok u) :
    r.meter.failure = none ∧ Ready {r with scopes := u} p.worksheet ∧
    ∀ n, reports.validation.Reports.validate r.reports r.program u r.facts true = .ok n →
      n.errors.val = 0 := by
  obtain ⟨d,read,load,e⟩ := entry.acquired
  have flat := (Configured.Absent.available read blank_fits load).levels
  obtain ⟨clear,_,_,_,_,root⟩ := start.resolved flat run post.complete post.clear
  have rooted := root.trans e.root
  obtain ⟨trace,_⟩ := resolution start run post.complete post.clear
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := trace.stages
  have steps := Settlement.updates settle
  have stable := Access.Placement.resolved trace
  rw [start.fields.table] at stable
  refine ⟨clear,⟨⟨?_,?_⟩,?_,?_,board e start stable steps post rooted
    (prelude read load stable) cover⟩,fun _ => post.valid e start steps stable rooted cover⟩
  · change r.program.bodies.val.length ≤ u.levels.val.length
    rw [completed_levels cover,List.length_append,List.length_replicate]
    omega
  · change ∀ p ∈ r.program.members.val, p.body.val < r.program.bodies.val.length
    rw [stable.members,stable.fixed.length]
    exact (Configured.Absent.Wiring.connected read blank_fits load).members
  · have bound := post.nodes
    unfold HostRules.nodeUnits at bound
    have big : 4294967295 ≤ Usize.max := by scalar_tac
    dsimp only
    omega
  · change u.regions.val = []
    rw [(completed cover).2,eager steps,start.eager]

end RustM4.Sheet.SourceSheetExposure
