import Proofs.M4.SourceRegistered

/-! The property count of a loaded program. Installing a module
begins with blank property vectors at the new positions, then
extends the member table once for every insertion. Splicing changes
the value of a member or expression without allocating a member. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent RustM2
open Lowering (enumerated iterates)
open Ownership (Distributed total propertyCount change_total)

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

namespace LoadedCount

private theorem prefixed {tree : raw.Tree} (prior : Distributed g)
    (len : h.bodies.val.length = g.bodies.val.length + tree.bodies.val.length)
    (same : h.members = g.members)
    (empty : ∀ i s, tree.bodies.val[i]? = some s →
      ∃ a, h.bodies.val[g.bodies.val.length + i]? = some a ∧ Lowering.Empty a)
    (stay : ∀ j, j < g.bodies.val.length → h.bodies.val[j]? = g.bodies.val[j]?) :
    Distributed h := by
  have counts : h.bodies.val.map propertyCount =
      g.bodies.val.map propertyCount ++ List.replicate tree.bodies.val.length 0 := by
    apply List.ext_getElem
    · simp [len]
    intro i hi _
    rw [List.getElem_map]
    by_cases earlier : i < g.bodies.val.length
    · have kept := (stay i earlier).trans (List.getElem?_eq_getElem earlier)
      rw [List.getElem_append_left (by simpa),List.getElem_map,
        (List.getElem?_eq_some_iff.mp kept).choose_spec]
    have low : i - g.bodies.val.length < tree.bodies.val.length := by
      rw [List.length_map] at hi
      omega
    obtain ⟨a,atBody,_,blank,_⟩ := empty _ _ (List.getElem?_eq_getElem low)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt earlier)] at atBody
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt earlier),
      List.getElem_replicate,(List.getElem?_eq_some_iff.mp atBody).choose_spec]
    simp [propertyCount,blank]
  unfold Distributed total at prior ⊢
  simp [counts,same,prior]

private theorem append {unit : graph.Unit} {t : Slice U16} {cap : Usize}
    {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) (prior : Distributed g)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Distributed h := by
  obtain ⟨a,_,_,_,_,_,count,_,same,_,unused,stay,sizes,run⟩ :=
    Lowering.initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have placed : Wiring.Placed (Lowering.baseOf unit g) d.tree a :=
    ⟨(ParserRoom.Shells.links read).1,(ParserRoom.PatternSlots.parsed read).groups,
      by simp [Lowering.baseOf,count],by simp [Lowering.baseOf,sizes.patterns]⟩
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  exact (Wiring.EagerStep.owners rest (by simp [enumerated]) pass (List.Subset.refl _)
    placed).counted (prefixed (tree := d.tree) prior count same unused stay)

theorem initial {price} (first : Departure price o l g n tasks) : Distributed g := by
  cases first with
  | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
    have root := Wiring.source_bodies stage read (ParserRoom.PatternSlots.parsed read).groups
    exact (Wiring.EagerStep.install stage.install).counted root.2.2

private theorem mark {id unit} (prior : Distributed g) (edit : Marked g h id unit) :
    Distributed h := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  change total propertyCount bs.val = g.members.val.length
  rw [set,←show total propertyCount g.bodies.val = g.members.val.length from prior]
  cases unit with
  | none => exact Nat.add_right_cancel (change_total propertyCount get {a with pending := true})
  | some u => exact Nat.add_right_cancel (change_total propertyCount get {a with module := some u})

private theorem splice {node holder id} (prior : Distributed g)
    (edit : Replacement g h node holder id) : Distributed h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact prior
  | some =>
    obtain ⟨_,ms,_,rfl,set⟩ := edit
    change total propertyCount g.bodies.val = ms.val.length
    rw [set,List.length_set]
    exact prior

private theorem flags {ps} (prior : Distributed g) (marks : SourceImage.Flags g ps h) :
    Distributed h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (mark prior edit)

private theorem issued (prior : Distributed g) (cap : Capacity g (spare 380 l))
    (step : Issued l g r item k h out todo tasks) : Distributed h := by
  cases step with
  | unchanged same =>
    rw [same]
    exact prior
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [tagged]
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    exact mark (append read prior ready.indexed fit put.appended.1) put.tagged

theorem after (prior : Distributed g) (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Distributed h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact flags prior edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    exact issued prior before.loaded.state.reserve.graph (issued_stack room fetch)
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact splice prior edit
  | closed _ _ edit _ => exact splice prior edit

end LoadedCount

theorem Journey.distributed (path : Journey 380 o l g n units tasks) : Distributed g := by
  induction path with
  | beginAt first => exact LoadedCount.initial first
  | advance _ before _ _ _ _ _ step _ _ ih => exact LoadedCount.after ih (before.work _) step

end RustM4.SourceAdmission.SourceBranches
