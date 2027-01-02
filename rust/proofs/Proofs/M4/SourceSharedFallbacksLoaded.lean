import Proofs.M4.SourceSharedFallbacksLevels
import Proofs.M4.SourceSharedFallbacksParser

/-! The choice of receivers survives the loader. A document moves its cells
behind the stored ones and keeps its own choice there. What its declarations
add is no new dot. A splice overwrites a call, so the cells stay the same. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel Lowering RustM2
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step
open Access.Root

variable {g h : graph.Graph}

private def Chosen (g : graph.Graph) : Prop := ∃ K, Fine K (terms g)

private theorem Chosen.same (prior : Chosen g) (nodes : h.nodes = g.nodes) : Chosen h := by
  unfold Chosen terms
  rwa [nodes]

private theorem moved {r : lower.Region} {t d names} {f : raw.Form} {e : graph.Term}
    (image : Image r t d names f e) : ofTerm e = shift r.nodes.val (ofForm f) := by
  cases image with
  | grace edge => exact congrArg Cell.grace edge
  | dot edge _ _ back => exact congrArg₂ Cell.dot edge back
  | _ => rfl

/-- The document follows the old cells, and its declarations follow the document. -/
private theorem Chosen.append {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {region}
    (prior : Chosen g) (own : ∃ K, Fine K (forms d.tree)) (index : Words.Indexed g.names)
    (fit : Lowering.Budget unit g t d) (call : lower.append unit t d g = .ok (region,h)) :
    Chosen h := by
  obtain ⟨keep,_⟩ := Configured.Absent.appended_arrays index fit.tables call
  obtain ⟨a,_,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Configured.Absent.Growth.owners rest (by simp [enumerated]) pass).adds
  have size : (terms g).length = g.nodes.val.length := by simp [terms]
  have cells : terms a = terms g ++ (forms d.tree).map (shift (terms g).length) := by
    apply List.ext_getElem?
    intro i
    by_cases low : i < g.nodes.val.length
    · have inside : i < a.nodes.val.length := by rw [sizes.nodes]; omega
      have same := (adds.preserved i _ (List.getElem?_eq_getElem inside)).symm.trans
        (keep i _ (List.getElem?_eq_getElem low))
      rw [List.getElem?_append_left (by rwa [size])]
      simp [terms,inside,low,Option.some.inj same]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    rw [List.getElem?_append_right (by rw [size]; exact Nat.le_add_right _ _),size,
      Nat.add_sub_cancel_left]
    cases read : d.tree.nodes.val[k]? with
    | none =>
      have over := List.getElem?_eq_none_iff.mp read
      have none : a.nodes.val[g.nodes.val.length + k]? = none :=
        List.getElem?_eq_none (by rw [sizes.nodes]; omega)
      simp [terms,forms,read,none]
    | some e =>
      obtain ⟨y,found,image,_⟩ := data.nodes k e read
      change a.nodes.val[g.nodes.val.length + k]? = some y at found
      simp only [terms,forms,List.getElem?_map,found,read,Option.map_some]
      exact congrArg some (moved image)
  obtain ⟨_,old⟩ := prior
  obtain ⟨_,new⟩ := own
  obtain ⟨M,fine⟩ := old.join new
  rw [← cells] at fine
  obtain ⟨more,eq⟩ : terms a <+: terms h := by
    rw [List.prefix_iff_getElem?]
    intro i inside
    have stored : i < a.nodes.val.length := by simpa [terms] using inside
    simp [terms,adds.preserved i _ (List.getElem?_eq_getElem stored)]
  refine ⟨M,?_⟩
  rw [← eq]
  refine fine.add fun x mem => fine.later ?_
  have hit : x ∈ terms h := eq ▸ List.mem_append_right _ mem
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp hit
  rcases adds.terms e seen with saved | made
  · exact fine.each _ (List.mem_map.mpr ⟨e,saved,rfl⟩)
  generalize e.term = z at made ⊢
  cases made <;> trivial

private theorem Chosen.marked {id unit} (prior : Chosen g)
    (edit : SourceImage.Marked g h id unit) : Chosen h := by
  obtain ⟨_,_,_,rfl,_⟩ := edit
  exact prior

private theorem Chosen.flags {ps} (prior : Chosen g) (marks : SourceImage.Flags g ps h) :
    Chosen h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (prior.marked edit)

/-- A call and the block after it are the same cell. -/
private theorem Chosen.spliced {node holder id w} (prior : Chosen g) (call : Literal g node w)
    (edit : Replacement g h node holder id) : Chosen h := by
  cases holder with
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact prior
  | none =>
    obtain ⟨e,ns,get,rfl,set⟩ := edit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,here,_⟩ := call
    cases Option.some.inj (get.symm.trans here)
    have cells : terms {g with nodes := ns} = terms g := by
      simp only [terms,set,List.map_set]
      apply List.ext_getElem?
      intro i
      by_cases same : node.val = i
      · subst same
        rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp get).choose),
          List.getElem?_map,get]
        rfl
      rw [List.getElem?_set_ne same]
    rw [Chosen,cells]
    exact prior

private theorem Chosen.slot {k i} (prior : Chosen g) (call : graph.Graph.slot g k = .ok (i,h)) :
    Chosen h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact prior

variable {l k : Loader} {o : Origin} {r out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}

/-- The document of the caller, below the native definitions. -/
private theorem initial {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {ops p v region} (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (native : prelude.install h ops = .ok (p,v)) : Chosen v := by
  obtain ⟨index,budget⟩ := root_budget read first
  have empty : g.nodes.val = [] :=
    List.length_eq_zero_iff.mp (ParserRoom.offsets first).nodes
  have blank : Chosen g := ⟨fun _ => (false,0),by simp [terms,empty],nofun⟩
  exact (blank.append (parsed read) index budget call).same (source_prelude_placement native).1

private theorem issued {q : Request} {item : SourceImage.Resource} (prior : Chosen g)
    (cap : Capacity g (spare 380 l)) (step : Issued l g q item k h out todo tasks) :
    Chosen h := by
  cases step with
  | unchanged same => exact prior.same (by rw [same])
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    rw [tagged]
    exact (prior.append (parsed read) ready.indexed fit put.appended.1).marked put.tagged

private theorem after (prior : Chosen g) (before : Walking 380 o l g units (x :: todo))
    (head : AtHead o l g x) (run : Loader.step l g r o.table x = .ok (k,h,out))
    (step : Effect o l g r units todo x k h out ids tasks) : Chosen h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.flags edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    exact issued prior before.loaded.state.reserve.graph (issued_stack room fetch)
  | @cached c y t word item u s id _ _ _ chosen _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ =>
      cases tag : y.branch with
      | some w =>
        obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
        exact prior.flags edits
      | none =>
        obtain ⟨reads,_⟩ := head tag t word item chosen
        obtain ⟨key,form,spelling,_⟩ := chosen.written
        exact prior.spliced (reads.literal key word form spelling) edit
  | closed frame _ edit _ =>
    obtain ⟨_,_,literal,_⟩ := frame.literal
    exact prior.spliced literal edit

private theorem travelled (path : Journey 380 o l g r units tasks) : Chosen g := by
  induction path with
  | beginAt first =>
    cases first with
    | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
      exact (initial read stage.first stage.appended stage.install).same rfl
  | advance _ before _ _ _ head run step _ _ ih => exact after ih (before.work _) head run step

/-- All dots of a loaded program fit one choice of receivers. -/
theorem input_fine (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : ∃ K, Fine K (terms l.program) := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,_,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    have kept := (Unloaded.Flags.history history idle).2.other
    exact ((initial read first placed native).same (by rw [kept])).slot slot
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
    obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
    exact ((travelled path).same rfl).slot slot

end RustM4.Configured.SourceSharedFallbacks
