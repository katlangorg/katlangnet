import Proofs.M4.SourceWrittenImage

/-! The raw jobs reachable from the root of a returned document. Both
arenas of its tree are finite, so a list of original records can cover
exactly these jobs with one record for each. The parser has stored the
target of every edge when it returns, also in a partial document with
errors. Nothing here needs an acyclic tree, a body that is used only once
or a completed scan. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceBranches SourceBranches.Expansion

namespace SourceReachableJobs

open SourceFormJobs SourceDeclaredJobs
open Host.Storage (addresses covered)

variable {a : raw.Tree} {j : Job} {x : Record}

/-- One record per address of an arena, in address order. -/
private def entries {α : Type} (v : RustM2.Vec α) (head : Usize → Job)
    (below : α → List Job) : List Record :=
  (addresses v).filterMap fun i => v.val[i.val]?.map fun e => Record.mk (head i) (below e) 0

private def originals (a : raw.Tree) : List Record :=
  entries a.bodies .body (fun s => source_rows a s ++ declared a s.declarations.val) ++
  entries a.nodes .row (fun e => uses a e.form)

private theorem recorded : x ∈ originals a ↔ Original a x := by
  constructor
  · intro hit
    rcases List.mem_append.mp hit with hit | hit <;>
      obtain ⟨_,_,get⟩ := List.mem_filterMap.mp hit <;>
      obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp get
    · exact .scope read
    exact .row read
  intro item
  cases item with
  | @scope i s read =>
    refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨i,?_,by rw [read,Option.map_some]⟩)
    exact (covered _ _).mpr (List.getElem?_eq_some_iff.mp read).choose
  | @row i e read =>
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨i,?_,by rw [read,Option.map_some]⟩)
    exact (covered _ _).mpr (List.getElem?_eq_some_iff.mp read).choose

private theorem heads {α : Type} (v : RustM2.Vec α) (head : Usize → Job) (below : α → List Job) :
    (entries v head below).map Record.head = (addresses v).map head := by
  rw [entries,List.map_filterMap,← List.filterMap_eq_map]
  refine List.filterMap_congr fun i hit => ?_
  simp [List.getElem?_eq_getElem ((covered v i).mp hit)]

/-- Different addresses give different heads. -/
private theorem once (a : raw.Tree) : ((originals a).map Record.head).Nodup := by
  have apart {α : Type} (v : RustM2.Vec α) : (addresses v).Nodup :=
    List.nodup_ofFn.mpr fun _ _ eq => Fin.ext (congrArg UScalar.val eq)
  rw [originals,List.map_append,heads,heads]
  refine List.nodup_append.mpr
    ⟨(apart _).map fun _ _ => Job.body.inj,(apart _).map fun _ _ => Job.row.inj,?_⟩
  simp

/-- The arena of a source job holds its address. A cursor into a list
of children belongs only to the discovery stack. -/
private def Stored (a : raw.Tree) : Job → Prop
  | .body i => i.val < a.bodies.val.length
  | .row i => i.val < a.nodes.val.length
  | .rest .. => False

private theorem Stored.original (inside : Stored a j) : ∃ x, Original a x ∧ x.head = j := by
  cases j with
  | body => exact ⟨_,.scope (List.getElem?_eq_getElem inside),rfl⟩
  | row => exact ⟨_,.row (List.getElem?_eq_getElem inside),rfl⟩
  | rest => exact inside.elim

private theorem rows_stored (safe : ParserRoom.Operands.Safe a) {i : raw.Bundle}
    (mem : j ∈ SourceFormJobs.rows a i) : Stored a j := by
  cases get : a.bundles.val[i.val]? with
  | none => simp [SourceFormJobs.rows,get] at mem
  | some ns =>
    simp only [SourceFormJobs.rows,get,Option.map_some,Option.getD_some] at mem
    obtain ⟨n,hit,rfl⟩ := List.mem_map.mp mem
    exact safe.rows ns (List.mem_of_getElem? get) n hit

/-- A dot also stores its fallback, which is not among these uses. -/
private theorem uses_stored (safe : ParserRoom.Operands.Safe a) (links : ParserRoom.Shells.Links a)
    {e : raw.Expr} (seen : e ∈ a.nodes.val) (mem : j ∈ uses a e.form) : Stored a j := by
  have nodes := safe.nodes e seen
  have blocks := links.blocks e seen
  generalize e.form = f at nodes blocks mem
  cases f with
  | Number | Text | Boolean | Resolve | Empty | Load | Placeholder => cases mem
  | Block =>
    cases List.mem_singleton.mp mem
    exact (blocks _ rfl).1
  | Grace | Spread | Unary =>
    cases List.mem_singleton.mp mem
    exact nodes
  | Binary =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nodes.1
    cases List.mem_singleton.mp mem
    exact nodes.2
  | Capture | List => exact rows_stored safe mem
  | Select | Call =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nodes
    exact rows_stored safe mem
  | Dot _ _ args =>
    cases args with
    | none =>
      cases List.mem_singleton.mp mem
      exact nodes.1
    | some =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact nodes.1
      exact rows_stored safe mem
  | Comparison n k =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nodes
    cases get : a.links.val[k.val]? with
    | none => simp [get] at mem
    | some ls =>
      simp only [get,Option.map_some,Option.getD_some] at mem
      obtain ⟨l,hit,rfl⟩ := List.mem_map.mp mem
      exact safe.links ls (List.mem_of_getElem? get) l hit

private theorem destination_stored (links : ParserRoom.Shells.Links a) {s : raw.Scope}
    (seen : s ∈ a.bodies.val) {q : raw.Declaration} (mem : q ∈ s.declarations.val)
    {k : raw.Body} (dest : k ∈ destinations a q) : Stored a (.body k) := by
  cases q with
  | Property =>
    cases List.mem_singleton.mp dest
    exact (links.props s seen _ mem _ _ _ _ rfl).1
  | Assignment =>
    cases List.mem_singleton.mp dest
    exact (links.assign seen mem).2
  | Clauses i =>
    cases get : a.groups.val[i.val]? with
    | none => simp [destinations,get] at dest
    | some g =>
      simp only [destinations,get,Option.map_some,Option.getD_some] at dest
      obtain ⟨c,hit,rfl⟩ := List.mem_map.mp dest
      exact (links.arms g (List.mem_of_getElem? get) c hit).1

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

/-- The facts about the parser supply every bound. The last edge of a
path is enough, so no induction over the path is needed. -/
private theorem pursued_stored (read : parser.parse t cap profile = .ok d) (path : Pursued d j) :
    Stored d.tree j := by
  have safe := ParserRoom.Operands.parsed read
  obtain ⟨links,start⟩ := ParserRoom.Shells.links read
  cases path with
  | start eq => exact (start _ eq).1
  | field _ _ mem => exact (List.mem_append.mp mem).elim (rows_stored safe) (rows_stored safe)
  | member _ get mem dest => exact destination_stored links (List.mem_of_getElem? get) mem dest
  | operand _ get mem => exact uses_stored safe links (List.mem_of_getElem? get) mem

private theorem below_pursued (item : Original d.tree x) (path : Pursued d x.head)
    (edge : j ∈ x.below) : Pursued d j := by
  cases item with
  | row get => exact .operand path get edge
  | scope get =>
    rcases List.mem_append.mp edge with row | body
    · exact .field path get row
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp body
    obtain ⟨_,mem,dest⟩ := List.mem_flatMap.mp hit
    exact .member path get mem dest

end SourceReachableJobs

open SourceReachableJobs

/-- One original record for each reachable source job. The initial body
and the children of these records are the same jobs once more. Only the
sets agree here, since a child may be requested several times. -/
theorem source_reachable_jobs {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {b : raw.Body} (read : parser.parse t cap profile = .ok d)
    (root : d.root = some b) :
    ∃ rs : List Record, (∀ a ∈ rs, Original d.tree a) ∧
      (rs.map Record.head).Nodup ∧
      (∀ j, j ∈ rs.map Record.head ↔ Pursued d j) ∧
      ∀ j, j ∈ Job.body b :: rs.flatMap Record.below ↔ Pursued d j := by
  classical
  let rs := (originals d.tree).filter (Pursued d ·.head)
  have kept {x : Record} : x ∈ rs ↔ Original d.tree x ∧ Pursued d x.head :=
    List.mem_filter.trans (and_congr recorded decide_eq_true_iff)
  refine ⟨rs,fun x hit => (kept.mp hit).1,(once _).sublist (List.filter_sublist.map _),?_,?_⟩
  · intro j
    constructor
    · intro hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact (kept.mp mem).2
    intro path
    obtain ⟨x,item,rfl⟩ := (pursued_stored read path).original
    exact List.mem_map_of_mem (kept.mpr ⟨item,path⟩)
  intro j
  constructor
  · intro hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact .start root
    obtain ⟨x,mem,edge⟩ := List.mem_flatMap.mp hit
    exact below_pursued (kept.mp mem).1 (kept.mp mem).2 edge
  intro path
  have next {x : Record} (item : Original d.tree x) (live : Pursued d x.head)
      (edge : j ∈ x.below) : j ∈ Job.body b :: rs.flatMap Record.below :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,kept.mpr ⟨item,live⟩,edge⟩)
  cases path with
  | start eq =>
    cases Option.some.inj (eq.symm.trans root)
    exact List.mem_cons_self
  | field live get mem => exact next (.scope get) live (List.mem_append_left _ mem)
  | member live get mem dest =>
    exact next (.scope get) live (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,mem,dest⟩)))
  | operand live get mem => exact next (.row get) live mem

end RustM4.SourceAdmission
