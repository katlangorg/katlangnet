import Proofs.M4.SourceReachedSettlementTokens
import Proofs.M4.SourceScheduledSettlementEntry
import Proofs.M4.SourcePreludePlacement
import Proofs.M4.SourceScanAddress
import Proofs.M4.SourceLoadedStart
import Proofs.M4.BillHistory

/-! The marks of a loaded program. Each document moves its nodes by the
length of the old table and brings at most as many marks as it has units
of text. A splice overwrites a call, so it leaves marks and reads alone.
The loader sends at most 256 requests. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel Lowering RustM2
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step

/-- Marks stand above plain reads, and all of them together are at most n. -/
def Ledger (g : graph.Graph) (n : Nat) : Prop :=
  (∀ e ∈ g.nodes.val, ∀ x l q, e.term = .Grace x l q →
    ∃ c k, g.nodes.val[x.val]? = some c ∧ c.term = .Read k) ∧
  ∃ known : List (Nat × Nat),
    (∀ e ∈ g.nodes.val, ∀ x l q, e.term = .Grace x l q → (x.val,l.val + q.val) ∈ known) ∧
    (known.map Prod.snd).sum ≤ n

variable {g h : graph.Graph} {n m : Nat}

theorem Ledger.same (prior : Ledger g n) (nodes : h.nodes = g.nodes) (le : n ≤ m) :
    Ledger h m := by
  obtain ⟨plain,known,all,sum⟩ := prior
  unfold Ledger
  rw [nodes]
  exact ⟨plain,known,all,sum.trans le⟩

private theorem origin {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
    {g a h : graph.Graph} (data : Rebased (baseOf unit g) t d a) (sizes : Sizes g a d.tree)
    (first : Lowering.Keeps g.nodes.val h.nodes.val)
    (last : Lowering.Keeps a.nodes.val h.nodes.val)
    {e : graph.Expression} (mem : e ∈ a.nodes.val) :
    e ∈ g.nodes.val ∨
      ∃ x ∈ d.tree.nodes.val, Image (baseOf unit g) t d a.names x.form e.term := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  by_cases prior : i < g.nodes.val.length
  · have same := (last i e get).symm.trans (first i _ (List.getElem?_eq_getElem prior))
    cases Option.some.inj same
    exact .inl (List.getElem_mem prior)
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  rw [sizes.nodes] at bound
  have inside : i - g.nodes.val.length < d.tree.nodes.val.length := by omega
  obtain ⟨_,found,image,_⟩ := data.nodes _ _ (List.getElem?_eq_getElem inside)
  change a.nodes.val[g.nodes.val.length + _]? = _ at found
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt prior)] at found
  cases Option.some.inj (get.symm.trans found)
  exact .inr ⟨_,List.getElem_mem inside,image⟩

/-- A new document adds the marks of its own text. -/
theorem Ledger.append {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {region}
    (prior : Ledger g n) (paid : Paid d.tree.nodes.val m)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (region,h)) : Ledger h (n + m) := by
  obtain ⟨keep,_⟩ := Configured.Absent.appended_arrays index fit.tables call
  obtain ⟨a,_,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Configured.Absent.Growth.owners rest (by simp [enumerated]) pass).adds
  obtain ⟨plain,known,all,sum⟩ := prior
  obtain ⟨extra,_,each,named,cost⟩ := paid
  have source : ∀ e ∈ h.nodes.val, ∀ x l q, e.term = .Grace x l q →
      (∃ c k, h.nodes.val[x.val]? = some c ∧ c.term = .Read k) ∧
        (x.val,l.val + q.val) ∈ known ++ extra.map (fun y => (g.nodes.val.length + y.1,y.2)) := by
    intro e mem x l q form
    rcases adds.terms e mem with saved | made
    · rcases origin data sizes keep adds.preserved saved with old | ⟨y,hit,image⟩
      · obtain ⟨c,k,read,bare⟩ := plain e old x l q form
        exact ⟨⟨c,k,keep _ _ read,bare⟩,List.mem_append_left _ (all e old x l q form)⟩
      rw [form] at image
      generalize shape : y.form = z at image
      cases image with
      | @grace i _ flags edge =>
        have entry := each y hit i flags shape
        obtain ⟨c,s,read,bare⟩ := named _ entry
        obtain ⟨u,found,image,_⟩ := data.nodes _ _ read
        rw [← edge] at found
        rw [bare] at image
        generalize outer : u.term = w at image
        cases image
        refine ⟨⟨u,_,adds.preserved _ _ found,outer⟩,List.mem_append_right _ ?_⟩
        refine List.mem_map.mpr ⟨_,entry,?_⟩
        simp only [Prod.mk.injEq,and_true]
        exact edge.symm
    rw [form] at made
    cases made
  refine ⟨fun e mem x l q form => (source e mem x l q form).1,_,
    fun e mem x l q form => (source e mem x l q form).2,?_⟩
  simp only [List.map_append,List.map_map,List.sum_append]
  have : (extra.map (Prod.snd ∘ fun y => (g.nodes.val.length + y.1,y.2))).sum =
      (extra.map Prod.snd).sum := rfl
  omega

private theorem Ledger.marked {id unit} (prior : Ledger g n)
    (edit : SourceImage.Marked g h id unit) : Ledger h n := by
  obtain ⟨_,_,_,rfl,_⟩ := edit
  exact prior.same rfl le_rfl

private theorem Ledger.flags {ps} (prior : Ledger g n) (marks : SourceImage.Flags g ps h) :
    Ledger h n := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (prior.marked edit)

/-- The overwritten entry was a call, so it is no operand of a mark. -/
private theorem Ledger.spliced {node holder id w} (prior : Ledger g n) (call : Literal g node w)
    (edit : Replacement g h node holder id) : Ledger h n := by
  cases holder with
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact prior.same rfl le_rfl
  | none =>
    obtain ⟨e,ns,get,rfl,set⟩ := edit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,here,_⟩ := call
    cases Option.some.inj (get.symm.trans here)
    obtain ⟨plain,known,all,sum⟩ := prior
    have keep : ∀ e ∈ ns.val, ∀ x l q, e.term = .Grace x l q → e ∈ g.nodes.val := by
      intro e mem x l q form
      rw [set] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact old
      cases form
    refine ⟨fun e mem x l q form => ?_,known,
      fun e mem x l q form => all e (keep e mem x l q form) x l q form,sum⟩
    obtain ⟨c,k,read,bare⟩ := plain e (keep e mem x l q form) x l q form
    refine ⟨c,k,?_,bare⟩
    change ns.val[x.val]? = some c
    rw [set,List.getElem?_set_ne]
    · exact read
    intro eq
    rw [← eq,get] at read
    cases read
    cases bare

variable {l k : Loader} {o : Origin} {r : reports.Reports} {out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}

private abbrev Held (g : graph.Graph) (units : List graph.Unit) :=
  Ledger g (2097152 * (units.length + 1))

/-- The root document and the native definitions. -/
theorem Ledger.initial {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {ops p v region} (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (native : prelude.install h ops = .ok (p,v)) : Ledger v 2097152 := by
  obtain ⟨index,budget⟩ := root_budget read first
  have empty : g.nodes.val = [] :=
    List.length_eq_zero_iff.mp (ParserRoom.offsets first).nodes
  have blank : Ledger g 0 := by
    unfold Ledger
    rw [empty]
    exact ⟨by simp,[],by simp,by simp⟩
  have placed := blank.append (parsed read) index budget call
  exact placed.same (source_prelude_placement native).1 (by omega)

private theorem fetched {q : Request} {item : SourceImage.Resource} (prior : Held g units)
    (cap : Capacity g (spare 380 l))
    (step : Fetch l g r q item units todo k h out ids tasks) : Held h ids := by
  cases step with
  | depth | count | nested => exact prior
  | @request width _ _ _ _ _ v depth count fit log answer =>
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact prior.same rfl le_rfl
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
        have placed := prior.append (parsed read) ready.indexed fit put.appended.1
        refine (placed.same rfl ?_).marked put.tagged
        rw [List.length_append,List.length_singleton]
        have := Nat.min_le_right (alloc.vec.Vec.deref s.text).val.length 2097152
        omega

private theorem after (prior : Held g units) (before : Walking 380 o l g units (x :: todo))
    (head : AtHead o l g x) (run : Loader.step l g r o.table x = .ok (k,h,out))
    (step : Effect o l g r units todo x k h out ids tasks) : Held h ids := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact Ledger.flags prior edits
  | fresh _ _ fetch =>
    exact fetched prior before.loaded.state.reserve.graph fetch
  | @cached c y t word item u s id _ _ _ chosen _ _ _ hit =>
    cases tag : y.branch with
    | some w =>
      obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
      exact Ledger.flags prior edits
    | none =>
      obtain ⟨reads,_⟩ := head tag t word item chosen
      obtain ⟨key,form,spelling,_⟩ := chosen.written
      cases hit with
      | over => exact prior
      | paid _ _ _ edit _ => exact Ledger.spliced prior (reads.literal key word form spelling) edit
  | closed frame _ edit _ =>
    obtain ⟨_,_,literal,_⟩ := frame.literal
    exact Ledger.spliced prior literal edit

private theorem travelled (path : Journey 380 o l g r units tasks) : Held g units := by
  induction path with
  | beginAt first =>
    cases first with
    | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
      exact (Ledger.initial read stage.first stage.appended stage.install).same rfl (by simp)
  | advance _ before _ _ _ head run step _ _ ih => exact after ih (before.work _) head run step

/-- Each installed document has its own request. -/
private theorem installed {resources state start events}
    (path : History resources state start g units events) :
    units.length ≤ state.sources.val.length := by
  have single : units.Nodup := by
    induction path with
    | base => exact .nil
    | words _ _ ih | pending _ _ _ ih | splice _ _ _ _ ih => exact ih
    | source _ fresh _ _ _ _ _ _ ih =>
      exact List.nodup_append.mpr ⟨ih,by simp,by
        intro a mem b hit eq
        cases List.mem_singleton.mp hit
        exact fresh (eq ▸ mem)⟩
  have inside : ∀ u ∈ units, u ≠ 0#usize ∧ u.val - 1 < state.sources.val.length := by
    intro u mem
    obtain ⟨s,entry,_⟩ := listed path mem
    exact ⟨entry.1,(List.getElem?_eq_some_iff.mp entry.2).choose⟩
  have slots : (units.map fun u => u.val - 1).Nodup := by
    refine List.Nodup.map_on ?_ single
    intro a one b two same
    have left := (inside a one).1
    have right := (inside b two).1
    apply UScalar.eq_of_val_eq
    have : a.val ≠ 0 := fun zero => left (UScalar.eq_of_val_eq zero)
    have : b.val ≠ 0 := fun zero => right (UScalar.eq_of_val_eq zero)
    omega
  have := List.Nodup.length_le_of_subset slots (l₂ := List.range state.sources.val.length) (by
    intro n mem
    obtain ⟨u,hit,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (inside u hit).2)
  simpa using this

/-- All marks of an admitted program together. -/
theorem input_ledger (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : Ledger l.program 538968064 := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  have recovered : ∀ {b j}, Ledger b 538968064 →
      graph.Graph.slot b .Inferred = .ok (j,l.program) → Ledger l.program 538968064 := by
    intro b j ready slot
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨_,_,slot⟩ := returned slot
    obtain ⟨_,same⟩ := Prod.mk.inj (Result.ok_injective slot)
    exact ready.same (by rw [← same]) le_rfl
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,_,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    have kept := (Unloaded.Flags.history history idle).2.other
    exact recovered ((Ledger.initial read first placed native).same (by rw [kept]) (by omega)) slot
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
    obtain ⟨_,_,_,_,_,path,before,_⟩ := atEnd
    refine recovered ((travelled path).same rfl ?_) slot
    have count := installed before.loaded.state.files.history
    have asked := before.loaded.state.files.requests.length_le
    have limit := before.loaded.booked.requests
    rw [List.length_map] at asked
    omega

end RustM4.Configured.SourceReachedSettlement.Marks
