import Proofs.M4.SourceScheduledResolutionParts
import Proofs.M4.SourceMemberOwner
import Proofs.M4.ImportRecords
import Proofs.M4.SourceReachedSettlementLedger

/-! Every member of a loaded program belongs to a stored body. A declaration
is stored together with an edit of its owner, so the owner is there. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel Lowering RustM2
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step
open Access.Root

/-- The owner of every member is a stored body. -/
def Owned (g : graph.Graph) : Prop := ∀ p ∈ g.members.val, p.owner.val < g.bodies.val.length

variable {g h v : graph.Graph} {i j : graph.Instance}

private theorem Owned.same (ok : Owned g) (members : h.members = g.members)
    (bodies : g.bodies.val.length ≤ h.bodies.val.length) : Owned h := by
  intro p hit
  rw [members] at hit
  exact (ok p hit).trans_le bodies

private theorem Owned.slot {k} (ok : Owned g) (call : graph.Graph.slot g k = .ok (i,h)) : Owned h := by
  obtain ⟨_,size⟩ := Lowering.SlotCount.slot call
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same rfl (by omega)

private theorem Owned.edit {a back} (ok : Owned g) (call : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) : Owned (back b) := by
  obtain ⟨_,rfl⟩ := PropertyOwners.slotOf call
  exact ok.same rfl (Lowering.put_length ..).ge

private theorem Owned.list {xs ps} (ok : Owned g) (call : graph.Graph.signature g xs = .ok (ps,h)) :
    Owned h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok

private theorem Owned.member {word m} (ok : Owned g) (call : prelude.member g i word j = .ok (m,h)) :
    Owned h := by
  unfold prelude.member graph.Graph.declare at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨read,rfl⟩ := PropertyOwners.slotOf edit
  intro p hit
  rw [Lowering.put_length]
  change p ∈ table.val at hit
  rw [Host.pushedAny push] at hit
  rcases List.mem_append.mp hit with old | new
  · exact ok p old
  cases List.mem_singleton.mp new
  exact (List.getElem?_eq_some_iff.mp read).choose

private theorem Owned.signature {k a b c} (ok : Owned g)
    (call : prelude.signature g k a b c = .ok (i,h)) : Owned h := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨x,_,_⟩,first,call⟩ := returned call
  have one : Owned x := by
    cases flag
    · iterate 5 obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      exact ok
    cases Result.ok_injective first
    exact ok
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨y,_⟩,second,call⟩ := returned call
  have two : Owned y := by
    cases flag
    · iterate 3 obtain ⟨_,_,second⟩ := returned second
      cases Result.ok_injective second
      exact one
    cases Result.ok_injective second
    exact one
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,_⟩,third,call⟩ := returned call
  have three : Owned z := by
    cases flag
    · iterate 3 obtain ⟨_,_,third⟩ := returned third
      cases Result.ok_injective third
      exact two
    cases Result.ok_injective third
    exact two
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ((three.slot slot).list list).edit edit _

private theorem Owned.register {word k a b c m} (ok : Owned g)
    (call : prelude.register g i word k a b c = .ok (m,h)) : Owned h := by
  unfold prelude.register at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  exact (Owned.signature (g := {g with names := names}) ok make).member call

private theorem Owned.math {long short a b} (ok : Owned g)
    (call : prelude.math g i j long short a b = .ok h) : Owned h := by
  simp only [prelude.math,lift,bind_ok] at call
  obtain ⟨⟨_,x⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,y⟩,canonical,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have made := ok.signature make
  have first := Owned.member (g := {x with names := names}) made canonical
  exact Owned.member (g := {y with names := lower}) first plain

private theorem Owned.operation {op} (ok : Owned g) (call : prelude.operation g i op = .ok h) :
    Owned h := by
  unfold prelude.operation at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨names,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  cases Result.ok_injective call
  exact (((Owned.slot (g := {g with names := names}) ok slot).list list).edit edit _).member publish

private theorem next {α : Type} {m : Result α} {f : α → Result graph.Graph}
    (arena : α → graph.Graph) (step : Returns (fun a => Owned (arena a)) m)
    (tail : ∀ a, Owned (arena a) → Returns Owned (f a)) : Returns Owned (Aeneas.Std.bind m f) := by
  intro h call
  obtain ⟨a,first,rest⟩ := returned call
  exact tail a (step a first) h rest

private theorem Owned.builtins (ok : Owned g) : Returns Owned (prelude.builtins g i) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat refine next Prod.snd (fun _ call => ok.register call) fun _ ok => ?_
  intro h call
  cases Result.ok_injective call
  exact ok

private theorem Owned.mathematics (ok : Owned g) : Returns Owned (prelude.mathematics g i j) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat refine next id (fun _ call => ok.math call) fun _ ok => ?_
  exact fun _ call => ok.math call

private theorem operations (i : graph.Instance) : ∀ it g, Owned g →
    Returns Owned (prelude.install_loop it g i) := by
  apply prelude.install_loop.fixpoint_induct i
    (motive := fun loop => ∀ it g, Owned g → Returns Owned (loop it g))
  · frame_admissible
  intro loop ih it g ok h call
  obtain ⟨⟨head,_⟩,_,call⟩ := returned call
  cases head with
  | none =>
    cases Result.ok_injective call
    exact ok
  | some op =>
    obtain ⟨_,put,call⟩ := returned call
    exact ih _ _ (ok.operation put) h call

private theorem Owned.install {ops p} (ok : Owned g) (call : prelude.install g ops = .ok (p,h)) :
    Owned h := by
  simp only [prelude.install,lift,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,standard,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨_,x⟩,space,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,extra,call⟩ := returned call
  iterate 4 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have made := (((ok.slot first).builtins _ standard).register load).slot space
  have last := operations _ _ _
    ((Owned.member (g := {x with names := names}) made key).mathematics _ pairs) _ extra
  exact last

/-- A new document declares its members in its own scopes. -/
private theorem Owned.append {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {region}
    (ok : Owned g) (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (region,h)) (members : Lowering.Keeps g.members.val h.members.val)
    (bodies : Lowering.Keeps g.bodies.val h.bodies.val) : Owned h := by
  obtain ⟨rfl,_⟩ := SlotCount.appended call
  intro p hit
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp hit
  by_cases old : k < g.members.val.length
  · have same := (members k _ (List.getElem?_eq_getElem old)).symm.trans read
    cases Option.some.inj same
    have low := ok _ (List.getElem_mem old)
    exact (List.getElem?_eq_some_iff.mp (bodies _ _ (List.getElem?_eq_getElem low))).choose
  have cap := (List.getElem?_eq_some_iff.mp read).choose.trans_le h.members.property
  obtain ⟨m,rfl⟩ : ∃ m : Usize, m.val = k := ⟨Usize.ofNatCore k (by
    simp [Usize.max,Usize.numBits] at cap ⊢
    omega),rfl⟩
  obtain ⟨_,_,_,_,_,stored,_⟩ := source_member_owner index fit call m p (by omega) read
  exact (List.getElem?_eq_some_iff.mp stored).choose

private theorem Owned.initial {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {ops p region} (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (native : prelude.install h ops = .ok (p,v)) : Owned v := by
  obtain ⟨index,budget⟩ := root_budget read first
  have none : g.members.val = [] ∧ g.bodies.val = [] := by
    unfold graph.Graph.empty at first
    obtain ⟨_,_,first⟩ := returned first
    obtain ⟨_,_,first⟩ := returned first
    obtain ⟨_,_,first⟩ := returned first
    cases Result.ok_injective first
    exact ⟨rfl,rfl⟩
  have blank : Owned g := by simp [Owned,none.1]
  exact (blank.append index budget call (by simp [Lowering.Keeps,none.1])
    (by simp [Lowering.Keeps,none.2])).install native

private theorem Owned.marked {id unit} (ok : Owned g) (edit : SourceImage.Marked g h id unit) :
    Owned h := by
  obtain ⟨_,bs,_,rfl,set⟩ := edit
  exact ok.same rfl (by simp [set])

private theorem Owned.flags {ps} (ok : Owned g) (marks : SourceImage.Flags g ps h) : Owned h := by
  induction marks with
  | none => exact ok
  | next edit _ ih => exact ih (ok.marked edit)

private theorem Owned.spliced {node holder id} (ok : Owned g) (edit : Replacement g h node holder id) :
    Owned h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ok.same rfl le_rfl
  | some =>
    obtain ⟨p,ms,get,rfl,set⟩ := edit
    intro q hit
    change q ∈ ms.val at hit
    rw [set] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact ok q old
    · exact ok p (List.mem_of_getElem? get)

variable {l k : Loader} {o : Origin} {r : reports.Reports} {out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}

private theorem fetched {q : Request} {item : SourceImage.Resource} (prior : Owned g)
    (cap : Capacity g (spare 380 l))
    (step : Fetch l g r q item units todo k h out ids tasks) : Owned h := by
  cases step with
  | depth | count | nested => exact prior
  | @request width _ _ _ _ _ v depth count fit log answer =>
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact prior
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate | invalid | deep => exact prior
      | @entered s sources out arena root a left held k xs saved clean low put _ _ _ scan eq =>
        rw [← sent_cost count log 380] at cap
        obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        rw [←same] at read
        have fit := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        obtain ⟨_,members,bodies,_⟩ := put.appended.2.2.1
        have placed := Owned.append (g := {g with names := _}) prior ready.indexed fit
          put.appended.1 members bodies
        exact placed.marked put.tagged

private theorem after (prior : Owned g) (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g r units todo x k h out ids tasks) : Owned h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact Owned.flags prior edits
  | fresh _ _ fetch => exact fetched prior before.loaded.state.reserve.graph fetch
  | @cached c y t word item u s id _ _ _ chosen _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact Owned.spliced prior edit
  | closed frame _ edit _ => exact Owned.spliced prior edit

private theorem travelled (path : Journey 380 o l g r units tasks) : Owned g := by
  induction path with
  | beginAt first =>
    cases first with
    | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
      exact (Owned.initial read stage.first stage.appended stage.install).same rfl le_rfl
  | advance _ before _ _ _ _ _ step _ _ ih => exact after ih (before.work _) step

/-- Every member of an admitted program has a stored owner. -/
theorem input_owned (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : Owned l.program := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,_,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    have kept := (Unloaded.Flags.history history idle).2
    exact ((Owned.initial read first placed native).same (by rw [kept.other]) kept.count.ge).slot slot
  cases inputs with
  | none => exact (idle (Absent.Bill.no_root image (.inl rfl))).elim
  | some table =>
    have clean := imported_clean fit read run idle
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,_,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_,_⟩ := atEnd
    exact ((travelled path).same rfl le_rfl).slot slot

end RustM4.Configured.SourceScheduledResolution
