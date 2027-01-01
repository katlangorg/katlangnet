import Proofs.M4.SourceWrittenSurveyLower

/-! Native declarations preserve the expression tables. Carry their
separation through acquisition, including splices and unit marks. -/

namespace RustM4.Configured.SourceWrittenSurvey.Apart

open Aeneas.Std katlang_kernel RustM2 Lowering SourceEntering

private def tables (g : graph.Graph) := (g.nodes,g.rows,g.links)

private def Added (g h : graph.Graph) : Prop := tables h = tables g

variable {g h v : graph.Graph} {i j : graph.Instance}

private theorem Added.same (eq : tables h = tables g) : Added g h := eq

private theorem Added.names (g : graph.Graph) (n : graph.Names) :
    Added g {g with names := n} := rfl

private theorem Added.trans (left : Added g h) (right : Added h v) : Added g v :=
  Eq.trans right left

private theorem slot {k} (call : graph.Graph.slot g (.Native k) = .ok (i,h)) :
    Added g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem written {a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) : Added g (back b) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  rfl

private theorem member {word m} (call : prelude.member g i word j = .ok (m,h)) :
    Added g h := by
  unfold prelude.member graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact written edit {a with properties}

private theorem configured {k xs params a back}
    (fresh : graph.Graph.slot g (.Native k) = .ok (i,h))
    (list : graph.Graph.signature h xs = .ok (params,v))
    (edit : graph.Graph.edit v i = .ok (a,back)) :
    Added g (back {a with parameters := params}) := by
  unfold graph.Graph.signature at list
  obtain ⟨_,_,list⟩ := returned list
  obtain ⟨_,_,list⟩ := returned list
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective list)
  exact (slot fresh).trans (written edit {a with parameters := params})

private theorem signature {k a b c} (call : prelude.signature g k a b c = .ok (i,h)) :
    Added g h := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨x,_,_⟩,first,call⟩ := returned call
  have one : tables x = tables g := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      rfl
    cases Result.ok_injective first
    rfl
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨y,_⟩,second,call⟩ := returned call
  have two : tables y = tables x := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      cases Result.ok_injective second
      rfl
    cases Result.ok_injective second
    rfl
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,_⟩,third,call⟩ := returned call
  have three : tables z = tables y := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      cases Result.ok_injective third
      rfl
    cases Result.ok_injective third
    rfl
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have before : Added g z := .same (three.trans (two.trans one))
  exact before.trans (configured fresh list edit)

private theorem register {word k a b c m}
    (call : prelude.register g i word k a b c = .ok (m,h)) : Added g h := by
  unfold prelude.register at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  exact ((Added.names g names).trans (signature make)).trans (member call)

private theorem paired {word short a b}
    (call : prelude.math g i j word short a b = .ok h) : Added g h := by
  simp only [prelude.math,lift,bind_ok] at call
  obtain ⟨⟨_,x⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,y⟩,publish,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have first := ((signature make).trans (.names x names)).trans (member publish)
  exact (first.trans (.names y lower)).trans (member plain)

private abbrev Advances (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (Added g) r

private theorem next {word k a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ m h, Advances h (f (m,h))) :
    Advances g (Aeneas.Std.bind (prelude.register g i word k a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact (register call).trans (tail m u _ run)

set_option maxHeartbeats 3400000 in
private theorem builtins (g : graph.Graph) (owner : graph.Instance) :
    Advances g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get
  cases Result.ok_injective get
  exact .same rfl

private theorem nextPair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances h (f h)) :
    Advances g (Aeneas.Std.bind (prelude.math g i j word short a b) f) := by
  intro t get
  obtain ⟨u,call,run⟩ := returned get
  exact (paired call).trans (tail u _ run)

set_option maxHeartbeats 3400000 in
private theorem mathematics (g : graph.Graph) (owner root : graph.Instance) :
    Advances g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine nextPair ?_
    intro _
  exact fun _ call => paired call

private theorem operation {op} (call : prelude.operation g i op = .ok h) : Added g h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  -- The argument loop returns just the names and patterns.
  obtain ⟨⟨names,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  cases Result.ok_injective call
  exact ((Added.names g names).trans (configured fresh list edit)).trans (member publish)

private theorem operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g i = .ok h) : Added g h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl
  | cons op ops ih =>
    obtain ⟨_,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact (operation put).trans (ih left call)

private theorem installed {ops p} (call : prelude.install g ops = .ok (p,h)) :
    Added g h := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,space⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨extra,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,last⟩,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have built := ((slot first).trans (builtins base owner _ std)).trans (register load)
  have published := ((built.trans (slot ns)).trans (.names space names)).trans (member key)
  have fixed := published.trans (mathematics top owner math _ pairs)
  have all := fixed.trans (operations (rest_start ops) extensions)
  exact all.trans (.names extra last)

private theorem initial (run : graph.Graph.empty = .ok g) : Safe g (fun _ => False) := by
  obtain ⟨_,get,_,_,_,_,_,rows,_⟩ := Lowering.start
  cases Result.ok_injective (run.symm.trans get)
  have size := ParserRoom.offsets run
  have none := List.length_eq_zero_iff.mp size.nodes
  refine ⟨nofun,?_,?_,?_⟩
  · simp [none]
  · intro v hit
    have mem : v.val ∈ g.rows.val.map (·.val) := List.mem_map.mpr ⟨_,hit,rfl⟩
    rw [rows,List.mem_singleton] at mem
    simp [mem]
  simp [List.length_eq_zero_iff.mp size.links]

private theorem redirect {F} (ok : Safe g F) {node : graph.Node} {e : graph.Expression}
    {id} {nodes : alloc.vec.Vec graph.Expression}
    (set : nodes.val = g.nodes.val.set node.val {e with term := .Block id}) :
    Safe {g with nodes} F := by
  have size : nodes.val.length = g.nodes.val.length := by rw [set,List.length_set]
  constructor <;> simp only [size]
  · exact ok.low
  case rows => exact ok.rows
  case links => exact ok.links
  intro k x hit
  by_cases same : node.val = k
  · subst k
    rw [set] at hit
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.getElem?_set_self (by simpa using low)] at hit
    cases Option.some.inj hit
    trivial
  rw [set,List.getElem?_set_ne same] at hit
  exact ok.nodes _ _ hit

theorem lasting : Lasting (fun g => ∃ F, Safe g F) where
  started read stage := by
    obtain ⟨index,budget⟩ := SourceAdmission.SourceBranches.root_budget read stage.first
    obtain ⟨F,ok⟩ := (initial stage.first).append read index budget stage.appended
    have eq := installed stage.install
    simp only [Added,tables,Prod.mk.injEq] at eq
    exact ⟨F,ok.same eq.1 eq.2.1 eq.2.2⟩
  renamed names old := old.elim fun F ok => ⟨F,ok.names names⟩
  marked old edit := by
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact old.elim fun F ok => ⟨F,ok.same rfl rfl rfl⟩
  spliced := by
    intro g h node holder id word old _ edit
    obtain ⟨F,ok⟩ := old
    cases holder with
    | some =>
      obtain ⟨_,_,_,rfl,_⟩ := edit
      exact ⟨F,ok.same rfl rfl rfl⟩
    | none =>
      obtain ⟨_,_,_,rfl,set⟩ := edit
      exact ⟨F,redirect ok set⟩
  lowered read old _ index fit call := old.elim fun _ ok => ok.append read index fit call
  slotted old run := old.elim fun F ok => ⟨F,ok.slot run⟩

end RustM4.Configured.SourceWrittenSurvey.Apart
