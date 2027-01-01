import Proofs.M4.SourceEnteringSound
import Proofs.M4.SourceScheduleWrapper

/-! The copy of each clause that can be selected is ready for the second load. This needs
what the passes leave of an accepted program, and that the text of a waiting clause is a
tree without modules. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open materialization.copy
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open SourceImage SourceImage.Discovery
open Host.Storage (TermAddress InRange)

/-- The text of a waiting clause is a tree that enters no module. One scan of one document
reads all of it. -/
def Waiting : Prop := ∀ t cap profile ops policy table d l, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → parser.parse t cap profile = .ok d →
    d.diagnostics.errors.val = 0 → acquire t d profile ops policy (some table) = .ok l →
      ∀ (i : graph.Instance) v, l.program.bodies.val[i.val]? = some v → v.pending = true →
        ∃ k u, Plain l.program [.body i] k u ∧ u ≤ 800000000

variable {g h : graph.Graph} {i : graph.Instance}

/-- The program of the gate has one more expression, the block of the root. -/
private theorem wrapped (c : Copies) (old : GraphAccess g) (flat : h.levels.val = []) (prior : g.levels.val = [])
    (nodes : h.nodes.val = g.nodes.val ++ [⟨.Block i,none,none⟩])
    (shape : h = {g with nodes := h.nodes, levels := h.levels}) (inside : i.val < g.bodies.val.length)
    (room : Host.Storage.cells g + 3 ≤ Usize.max) : GraphAccess h := by
  have bodies : h.bodies = g.bodies := by rw [shape]
  have rows : h.rows = g.rows := by rw [shape]
  have links : h.links = g.links := by rw [shape]
  have members : h.members = g.members := by rw [shape]
  have patterns : h.patterns = g.patterns := by rw [shape]
  have names : h.names = g.names := by rw [shape]
  have le : g.nodes.val.length ≤ h.nodes.val.length := by rw [nodes]; simp
  have keep : Onward g c h c :=
    ⟨⟨_,nodes.symm⟩,by rw [rows],by rw [links],by rw [members],by rw [bodies],names,
      fun _ _ hit => hit,fun _ _ hit => hit⟩
  have each : ∀ e ∈ h.nodes.val, e ∈ g.nodes.val ∨ e = ⟨.Block i,none,none⟩ := by
    rw [nodes]
    exact fun e mem => by simpa using mem
  obtain ⟨edges,safe⟩ := old
  refine ⟨⟨by rw [patterns]; exact edges.groups,by rw [bodies,members]; exact edges.properties,
    by rw [flat]; nofun,⟨?_,by rw [bodies]; exact edges.room.arms,by simp,
      by rw [links]; exact edges.room.links⟩,le_rfl,?_,by rw [members,bodies]; exact edges.members,
    fun e mem => ?_,by rw [rows]; exact fun r mem n hit => (edges.rows r mem n hit).trans_le le,
    by rw [links]; exact fun r mem n hit => (edges.chains r mem n hit).trans_le le,?_⟩,
    ⟨by rw [bodies,rows]; exact safe.opens,by rw [bodies,rows]; exact safe.outputs,
      by rw [bodies,members]; exact safe.properties,fun e mem => ?_,fun e mem f r term => ?_⟩⟩
  · simp only [Host.Storage.cells,bodies,rows,patterns,flat,prior,nodes,List.length_append,
      List.length_singleton,List.length_nil] at room ⊢
    omega
  · rw [bodies]
    intro a mem
    obtain ⟨one,two,three,four,five,six⟩ := edges.entries a mem
    refine ⟨by rw [rows]; exact one,by rw [rows]; exact two,by rw [patterns]; exact three,?_,?_,
      by rw [patterns]; exact six⟩
    · rw [flat]
      rw [prior] at four
      exact four
    generalize a.kind = kind at five ⊢
    cases kind <;> first | exact trivial | exact Nat.lt_of_lt_of_le five le
  · rcases each e mem with prior | rfl
    · exact keep.reads (edges.termsAt e prior)
    refine .inl (.ordinary ?_)
    change i.val < h.bodies.val.length
    rw [bodies]
    exact inside
  · rw [patterns]
    intro ps mem p hit
    have one := edges.patternsAt ps mem p hit
    change InRange g (.Patterns _) at one
    change InRange h (.Patterns _)
    change _ < h.patterns.val.length
    rw [patterns]
    exact one
  · rcases each e mem with prior | rfl
    · obtain ⟨es,read,short⟩ := safe.terms e prior
      exact ⟨es,keep.children read,short⟩
    exact ⟨[],rfl,Nat.zero_le _⟩
  rcases each e mem with prior | rfl
  · exact (safe.callees e prior f r term).trans_le le
  cases term

/-- The copier ran on the accepted program, and the item names the copy. -/
private theorem made_graph {b d : Analysis} {old item : modules.source.PendingBody}
    (made : materialization.copied b old = .ok (item,d)) :
    ∃ c, Copies.of b.program (alloc.vec.Vec.deref b.deferred.text)
        (Array.to_slice (Array.make 1#usize [old.body])) = .ok (c,d.program) ∧
      Copies.body c old.body = .ok item.body := by
  rw [materialization.copied] at made
  obtain ⟨_,slice,made⟩ := returned made
  cases Result.ok_injective slice
  obtain ⟨⟨_,_⟩,copy,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,place,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact ⟨_,copy,place⟩

private theorem begun {a b : Analysis} {r} (run : materialization.begin a r = .ok b) :
    b.program = a.program ∧ b.deferred = a.deferred := by
  rw [materialization.begin] at run
  iterate 4 obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

/-- The root of an accepted program is stored. -/
private theorem rooted {l : Loaded} {b : Analysis} (pass : passes l = .ok b) (yes : Eligible b)
    (root : b.root = some i) : i.val < b.program.bodies.val.length := by
  have join := Applied.join pass yes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,proof⟩ := join.route
  obtain ⟨_,_,_,_,_,_,_,rows,_⟩ := proof.actual
  rw [← join.root,root] at rows
  obtain ⟨_,read,_⟩ := Access.stored_head rows
  exact (List.getElem?_eq_some_iff.mp read).choose

private theorem wide {α : Type} {x : α} {xs : List α} (mem : x ∈ xs) (f : α → Nat) :
    f x ≤ (xs.map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)

/-- The bodies of a program that keeps the declarations of the loaded one have few members and
clauses. -/
private theorem few_fields {l : Loaded} (input : Schedule.Input l)
    (stable : Access.Placement.Stable l.program h) :
    h.bodies.val.length + h.members.val.length ≤ 33554432 ∧ ∀ x ∈ h.bodies.val,
      x.properties.val.length ≤ h.members.val.length ∧
        x.arms.val.length ≤ h.bodies.val.length := by
  obtain ⟨total,_,sum⟩ := Schedule.census ParserJobs.source_parser_actions input stable
  rw [Admit.Walk.total,List.length_flatMap] at total
  exact ⟨sum,fun x mem => ⟨(wide mem fun x => x.properties.val.length).trans total.le,
    (wide mem fun x => x.arms.val.length).trans (SourceScheduledChecks.few_arms input stable)⟩⟩

/-- The operations of the caller are members of the loaded program. -/
private theorem few_operations {t cap profile ops policy table} {l : Loaded} {b : Analysis}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok b.document)
    (load : acquire t b.document profile ops policy (some table) = .ok l) (yes : Eligible b)
    (input : Schedule.Input l) : ops.val.length ≤ l.program.members.val.length := by
  obtain ⟨clean,blocked,live⟩ := ParserJobs.source_parser_actions.documents
  obtain ⟨_,root⟩ := Option.isSome_iff_exists.mp (ParserRoom.clean_root read (by rw [yes.1]))
  obtain ⟨image,_⟩ :=
    (Expansion.start clean blocked live).addresses read fit legal (by simp [root]) load
  exact Unloaded.operations (Idle.acquired_catalogue image)
    (Schedule.initial_counts ParserJobs.source_parser_actions input).1

/-- The copy of each clause that can be selected is ready. -/
theorem copied_of (room : Roomy) (sound : Sound) (trees : Waiting) : Copied := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    s start item d made l got credit paid x read
  subst body
  obtain ⟨program,deferred⟩ := begun start
  obtain ⟨c,copy,place⟩ := made_graph made
  rw [program,deferred] at copy
  obtain ⟨_,load,saved,v,get,pending⟩ := Headers.entered call admitted arm
  cases Result.ok_injective (got.symm.trans load)
  obtain ⟨f,held,small⟩ := request_catalog fit legal call admitted arm load
  obtain ⟨_,id,_,y,_,_,_,again,pass,ready,pub',root',_,_,_,check⟩ :=
    Access.source_entry call admitted
  cases Result.ok_injective (again.symm.trans load)
  have same : y.document = a.document := by
    obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub' ready root'
    rw [eq]
  have parsed := (Route.entry call legal).1
  have load' := load
  rw [← same] at parsed load'
  obtain ⟨good,short,lists,growth⟩ := sound _ _ _ _ _ _ _ _ fit legal parsed load' pass ready
  have input := passes_input fit legal parsed load' pass ready
  have platform := RustM3.Driver.platform
  have operations := few_operations fit legal parsed load' ready input
  have declared := (few_fields input (.refl _)).1
  have prior : ∀ b, passes l = .ok b → Eligible b → Tables l.program b.program := by
    intro b pass' yes
    cases Result.ok_injective (pass.symm.trans pass')
    exact source_request_tables _ _ _ _ _ _ _ _ fit legal parsed load' pass yes
  obtain ⟨current,tables⟩ := published_tables call admitted load prior
  -- the accepted program
  obtain ⟨levels,nodes,shape,_⟩ := Access.admission_frame check
  have stable := Access.Placement.checked pass ready
  have listed := PropertyOwners.acquired load
  have flat : y.program.levels.val = [] := by rw [stable.levels]; exact listed.1
  have empty : a.program.levels.val = [] :=
    List.eq_nil_of_length_eq_zero (by rw [levels,flat]; rfl)
  have stable' : Access.Placement.Stable l.program a.program := by
    refine ⟨current.members,?_,?_,current.fields⟩
    · rw [shape]
      exact stable.names
    exact alloc.vec.Vec.eq_iff _ _ |>.mpr (empty.trans listed.1.symm)
  have edges : Ownership.Edges l.program := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := input
    exact edges
  have before : GraphAccess y.program := by
    obtain ⟨sum,fields⟩ := few_fields input stable
    refine handled_access edges stable (stable.listed listed) good short lists ?_ (by omega)
    intro x mem
    obtain ⟨_,_⟩ := fields x mem
    omega
  have access : GraphAccess a.program :=
    wrapped c before empty flat nodes shape (rooted pass ready root') (by omega)
  have zero : Ownership.containsRows a.program 0#usize [] := by
    obtain ⟨u,at_,none⟩ := (SourceRecording.loaded_empty input).1
    exact ⟨u,at_old tables.rows at_,none⟩
  have nested : Absent.Wiring.Nested a.program := by
    intro ps mem p hit
    have one := access.edges.patternsAt ps mem p hit
    unfold Absent.Wiring.EdgeAt
    cases kind : p.kind <;>
      simp only [Structural.subgroup,Structural.bare,InRange,kind] at one ⊢ <;> exact one
  have stored : Stored a.program := ⟨zero,nested,stable'.listed listed⟩
  obtain ⟨sum,fields⟩ := few_fields input stable'
  have narrow : ∃ p, Absent.Narrow a.program p ∧ p + credit + 4 ≤ Usize.max := by
    refine ⟨67108864,fun x mem => ?_,by omega⟩
    obtain ⟨_,_⟩ := fields x mem
    unfold Absent.fanout
    omega
  have heads : Headed a.program (alloc.vec.Vec.deref a.deferred.text) := by
    intro j z o at_ text
    have low := (List.getElem?_eq_some_iff.mp at_).choose
    rw [stable'.fixed.length] at low
    have old := List.getElem?_eq_getElem low
    cases Option.some.inj (text.symm.trans (saved j _ old))
    obtain ⟨_,_,params,_,named,_⟩ := edges.entries _ (List.mem_of_getElem? old)
    have more : l.program.patterns.val.length ≤ a.program.patterns.val.length := by
      rw [shape]
      exact lists
    have longer := tables.nodes.length_le
    refine ⟨params.trans_le more,?_⟩
    change match (l.program.bodies.val[j.val]).kind with
      | .Alias n _ _ => n.val < a.program.nodes.val.length
      | _ => True
    generalize (l.program.bodies.val[j.val]).kind = kind at named ⊢
    cases kind <;> first | exact trivial | exact Nat.lt_of_lt_of_le named longer
  obtain ⟨space,links⟩ := request_room room fit legal call admitted
  have roomy : CopyWalk.Room a.program 201326592 := by
    obtain ⟨_,_,_,_,_,_,_⟩ := space
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  -- the copy
  have cost := Catalog.transport_space f current tables
  obtain ⟨w,domain,price⟩ := (f.transport current tables).budget
  have inside : r.item.body ∈ w.domain := by
    rw [domain]
    exact held
  obtain ⟨c',p,left,again',done⟩ := copy_run (limit := 201326592) source_copy_destinations w
    (roots := Array.to_slice (Array.make 1#usize [r.item.body])) (i := r.item.body) rfl inside
    access zero roomy (by omega) (price.trans (by rw [cost]; exact small))
  cases Result.ok_injective (again'.symm.trans copy)
  have housed : Housed c r.item.body item.body := by
    refine (body_answer done.state.ok.bodies place).resolve_right fun miss => ?_
    obtain ⟨one,_⟩ := source_copy_root copy
    have eq := Result.ok_injective (one.symm.trans place)
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [← stable'.fixed.length,← miss.2,← eq,alloc.vec.Vec.len_val] at low
    exact Nat.lt_irrefl _ low
  obtain ⟨k,u,tree,few⟩ := trees _ _ _ _ _ _ _ _ fit legal parsed ready.1 load' _ _ get pending
  have forest := done.forest current tables saved
    (fun x mem => ⟨(edges.entries x mem).1,(edges.entries x mem).2.1⟩) tree [.body item.body]
    (.cons housed .nil)
  refine Poised.start ?_ read
  refine done.poised access heads stored ?_ (space.restrict (by omega)) (by omega) ?_ narrow
    ⟨k,u,forest,by omega⟩
  · intro j z at_
    exact (fields z (List.mem_of_getElem? at_)).1
  have more : Host.Storage.cells a.program = Host.Storage.cells y.program + 1 := by
    have one := congrArg List.length nodes
    rw [List.length_append,List.length_singleton] at one
    have two : a.program.bodies = y.program.bodies := by rw [shape]
    have three : a.program.rows = y.program.rows := by rw [shape]
    have four : a.program.patterns = y.program.patterns := by rw [shape]
    unfold Host.Storage.cells
    rw [one,two,three,four,levels]
    omega
  omega

end RustM4.Configured.SourceEntering
