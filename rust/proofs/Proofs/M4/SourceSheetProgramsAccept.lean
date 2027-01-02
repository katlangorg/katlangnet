import Proofs.M4.SourceSheetProgramsAdmit
import Proofs.M4.SourceSheetProgramsRegion
import Proofs.M4.SourceScheduleArena
import Proofs.M4.SourceVerdictNames
import Proofs.M4.SourceParserActions
import Proofs.M4.MemberPublication

/-! The admission verdict of an accepted worksheet. The wrapper that
admission appends to the program leads to the root alone, and both
algorithms below it are sober. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural

variable {t : Text} {p : Parsed} {a : Analysis} {d : raw.Document} {b g v : graph.Graph}
  {q : prelude.Prelude} {l : Loaded} {z : Analysis} {w : syntax.Worksheet} {m : budget.Meter}
  {s r : Analysis}

/-- An algorithm of the worksheet: the root or a clause that it declares. -/
inductive Lives (g : graph.Graph) : graph.Instance → Prop where
  | root : Lives g 0#usize
  | clause {y : graph.Algorithm} {m : graph.Member} {p : graph.Property} :
      g.bodies.val[(0#usize : Usize).val]? = some y → m ∈ y.properties.val →
      g.members.val[m.val]? = some p → Lives g p.body

/-- What `resolve` leaves on a worksheet. The scopes it leaves do not yet
know the rewritten heads, so the presentation leaves them open. -/
structure Solved (t : Text) (g : graph.Graph) (l : Loaded) (r : Analysis) (w : syntax.Worksheet) :
    Prop where
  complete : r.rewrites.complete = true
  clear : r.meter.failure = none
  errors : r.reports.errors.val = 0
  taken : r.reports.refused = false
  arena : Configured.Schedule.Arena r.program
  nodes : HostRules.nodeUnits r.program < 33554432
  links : HostRules.linkUnits r.program < 134217728
  apart : ∀ i j x y, Lives r.program i → Lives r.program j → r.program.bodies.val[i.val]? = some x →
    r.program.bodies.val[j.val]? = some y → x.identity = y.identity → i = j
  kind : ∀ x, r.program.bodies.val[(0#usize : Usize).val]? = some x → x.kind = .Inferred
  outer : ∀ x, r.program.bodies.val[l.prelude.owner.val]? = some x → x.parameters = 0#usize
  kept : l.program.nodes.val <+: r.program.nodes.val
  grown : l.program.patterns.val <+: r.program.patterns.val
  drawn : ∃ u, Presents t g {r with scopes := u} w

private theorem source_words (x : Stages t p a d b g v q l z) :
    l.program.names.words.val.length < Usize.max := by
  obtain ⟨_,_,again,start,budget,_⟩ := ParserRoom.Meter.parser_storage t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans x.read)
  obtain ⟨_,_,v,stage⟩ := SourceImage.initial start budget
    (SourceImage.sufficient (SourceImage.allocation_room x.read) blank_fits)
  obtain ⟨safe,limit⟩ := Configured.Absent.indexed stage blank_fits x.read
    (ParserRoom.Extent.indices x.read)
  obtain ⟨_,_,actual,_,_,_,_,slot⟩ := Configured.Absent.loaded stage safe limit .Native ordinary
  cases Result.ok_injective (actual.symm.trans x.load)
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
  obtain ⟨_,_,slot⟩ := returned slot
  have keep := congrArg (fun p : graph.Instance × graph.Graph => p.2.names)
    (Result.ok_injective slot)
  change v.names = _ at keep
  dsimp only at keep
  rw [←keep]
  exact stage.ready.room.space.words

/-- Fields that no pass edits, read at one position. -/
theorem same_shell {g h : graph.Graph} (stable : Access.Placement.Stable g h) {i : Nat} {y}
    (read : h.bodies.val[i]? = some y) :
    ∃ x, g.bodies.val[i]? = some x ∧ y.properties = x.properties ∧ y.arms = x.arms ∧
      y.pending = x.pending := by
  have prior := congrArg (fun xs : List graph.Algorithm => xs[i]?) stable.fields
  simp only [List.getElem?_map,read,Option.map_some] at prior
  obtain ⟨x,at_,eq⟩ := Option.map_eq_some_iff.mp prior.symm
  exact ⟨x,at_,(congrArg graph.Algorithm.properties eq).symm,
    (congrArg graph.Algorithm.arms eq).symm,(congrArg graph.Algorithm.pending eq).symm⟩

/-- Each algorithm of the loaded worksheet has at most one clause, which
is the algorithm itself. -/
theorem own_arms {y row c} (e : Loads t p d g l y row c)
    (stable : Access.Placement.Stable l.program r.program) {i} (part : Lives r.program i) {x}
    (read : r.program.bodies.val[i.val]? = some x) : x.arms.val.length ≤ 1 ∧
      ∀ z ∈ x.arms.val, z.body = i := by
  obtain ⟨x0,at0,_,arms,_⟩ := same_shell stable read
  rw [arms]
  have scene := e.scene
  generalize p.worksheet = w at scene
  cases part with
  | root =>
    cases scene with
    | literal at_ main _ _ =>
      cases Option.some.inj (at0.symm.trans at_)
      simp [main.arms]
    | call at_ main _ =>
      cases Option.some.inj (at0.symm.trans at_)
      simp [main.arms]
  | clause body mem member =>
    obtain ⟨y0,here,props,_⟩ := same_shell stable body
    rw [props] at mem
    rw [stable.members] at member
    cases scene with
    | literal at_ main _ _ =>
      cases Option.some.inj (here.symm.trans at_)
      rw [main.members] at mem
      cases mem
    | call at_ main clause =>
      cases Option.some.inj (here.symm.trans at_)
      rw [main.members] at mem
      cases List.mem_singleton.mp mem
      cases Option.some.inj (member.symm.trans clause.member)
      cases Option.some.inj (at0.symm.trans clause.body)
      obtain ⟨z,one,self,_⟩ := clause.proc.arm
      rw [one]
      exact ⟨by simp,fun z' hit => by cases List.mem_singleton.mp hit; exact self⟩

theorem sober {y row c} (e : Loads t p d g l y row c)
    (stable : Access.Placement.Stable l.program r.program) (root : r.root = some 0#usize)
    (post : Solved t g l r p.worksheet) {i} (part : Lives r.program i) : Sober r.program i := by
  obtain ⟨u,drawn⟩ := post.drawn
  obtain ⟨_,id,x,ps,row,rootAt,body,_,_,params,none_,out,content⟩ := drawn
  have rootAt : r.root = some id := rootAt
  cases Option.some.inj (rootAt.symm.trans root)
  have body : r.program.bodies.val[(0#usize : Usize).val]? = some x := body
  cases part with
  | root =>
    refine ⟨x,ps,row,body,.inl (post.kind x body),(own_arms e stable .root body).1,?_,params,
      by rw [none_]; exact .nil,out⟩
    generalize p.worksheet = w at content
    cases w with
    | Literal v => rw [content.1]; simp
    | Application w => obtain ⟨_,eq,_⟩ := content; rw [eq]; simp
  | @clause y m prop at_ mem member =>
    have whole := Lives.clause at_ mem member
    cases Option.some.inj (body.symm.trans at_)
    obtain ⟨program,plan⟩ := e.plan
    generalize p.worksheet = w at content plan
    cases w with
    | Literal v => rw [content.1] at mem; cases mem
    | Application w =>
      obtain ⟨m',members,p',proc,params',item,call,callee,args,nodes,member',bodyAt,_,_,_,sort,
        _,_,props,_,_,head,binders,output,_⟩ := content
      rw [members] at mem
      cases List.mem_singleton.mp mem
      cases Option.some.inj (member.symm.trans member')
      cases program with
      | Literal => exact plan.elim
      | Call =>
        have ready := plan.1
        refine ⟨proc,params',item,bodyAt,.inr sort,(own_arms e stable whole bodyAt).1,
          by rw [props]; simp,head,?_,output⟩
        refine modest_binders e.keys ready.source.parameters ready.closed.unique ?_ binders
        exact (Elab.valid t _).mp ready.valid

private theorem loaded_input {y row c} (x : Stages t p a d b g v q l z) (e : Loads t p d g l y row c)
    (start : Started l m s) (room : Affordable l) : Configured.Schedule.Input l := by
  have legal : ¬Loading.Over t none := by rintro ⟨_,h,_⟩; cases h
  have doc : d.root = some 0#usize := by
    obtain ⟨_,root,_⟩ := x.fields
    exact root.symm.trans e.root
  obtain ⟨clean,blocked,live⟩ :=
    SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨image,edges⟩ := (SourceAdmission.SourceBranches.Expansion.start clean blocked live).addresses
    x.read blank_fits legal (by simp [doc]) x.load
  exact ⟨t,lexer.MAX_NOTICES,.Native,blank,ordinary,none,d,_,blank_fits,legal,x.read,doc,x.load,
    image,edges,room,start.policy.quiet,start.policy.measured⟩

/-- Storage of the final graph, before and after the wrapper. -/
theorem storage {y row c} (x : Stages t p a d b g v q l z) (e : Loads t p d g l y row c)
    (start : Started l m s) (room : Affordable l)
    (stable : Access.Placement.Stable l.program r.program) (post : Solved t g l r p.worksheet)
    (inside : (0#usize : Usize).val < r.program.bodies.val.length) {ns : alloc.vec.Vec graph.Expression}
    (nodes : ns.val = r.program.nodes.val ++ [⟨.Block 0#usize,none,none⟩]) :
    Host.Storage.Addressed r.program r.program.bodies.val.length ∧
    Host.Storage.Addressed {r.program with nodes := ns} r.program.bodies.val.length ∧
    2 * r.program.patterns.val.length < Usize.max ∧
    Admit.Walk.total r.program ≤ Usize.max := by
  have source := loaded_input x e start room
  obtain ⟨count,arms,limit⟩ := Configured.Schedule.census
    SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions source stable
  have listed := stable.listed (SourceImage.PropertyOwners.acquired x.load)
  have once := Clauses.SourceFields.distinct x.load stable
  obtain ⟨rest,_,size⟩ := post.arena.wrap listed once arms limit inside nodes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := source
  have flat : r.program.levels.val = [] := by
    rw [stable.levels]
    exact (Configured.Absent.available x.read blank_fits x.load).levels
  have groups : 0 < r.program.patterns.val.length := by
    obtain ⟨u,zero,_⟩ := e.blank
    have := (List.getElem?_eq_some_iff.mp zero).1
    have := post.grown.length_le
    omega
  have properties : ∀ a ∈ r.program.bodies.val, ∀ i ∈ a.properties.val,
      i.val < r.program.members.val.length := by
    intro a mem key atKey
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    obtain ⟨k,rfl⟩ := Lowering.address (lt.trans_le r.program.bodies.property)
    obtain ⟨_,prop,_⟩ := listed.2 k a get key atKey
    exact (List.getElem?_eq_some_iff.mp prop).choose
  have members : ∀ p ∈ r.program.members.val, p.body.val < r.program.bodies.val.length := by
    intro p hit
    rw [stable.members] at hit
    rw [stable.fixed.length]
    exact edges.members p hit
  have len : ns.val.length = r.program.nodes.val.length + 1 := by simp [nodes]
  have slots := rest.room.slots
  simp only [Host.Storage.cells,len] at slots size
  refine ⟨⟨groups,properties,by simp [flat],⟨?_,rest.room.arms,rest.room.parents,rest.room.links⟩,
    le_rfl,post.arena.bodies,members,post.arena.terms,post.arena.rows,post.arena.operands,
    post.arena.patterns⟩,⟨groups,properties,by simp [flat],rest.room,le_rfl,rest.bodies,members,
    rest.terms,rest.rows,rest.chains,rest.patterns⟩,by omega,
    count.le.trans r.program.members.property⟩
  simp only [Host.Storage.cells]
  omega

/-- The admission pass accepts the worksheet. -/
theorem accepted {y row c} (x : Stages t p a d b g v q l z) (e : Loads t p d g l y row c)
    (start : Started l m s) (room : Affordable l)
    (stable : Access.Placement.Stable l.program r.program) (root : r.root = some 0#usize)
    (post : Solved t g l r p.worksheet) {v h}
    (call : admission.check_root r.program 0#usize = .ok (v,h)) : v = .Admitted := by
  have flat : r.program.levels.val = [] := by
    rw [stable.levels]
    exact (Configured.Absent.available x.read blank_fits x.load).levels
  obtain ⟨size,nodes,_⟩ := Access.admission_frame call
  have flat' : h.levels.val = [] :=
    List.eq_nil_of_length_eq_zero (by rw [size,flat]; rfl)
  obtain ⟨i,acc,at_,last,hit,frame,_,run⟩ := SourceAdmission.wrapped call flat'
  obtain ⟨u,drawn⟩ := post.drawn
  have inside : (0#usize : Usize).val < r.program.bodies.val.length := by
    obtain ⟨_,id,_,_,_,rootAt,body,_⟩ := drawn
    have rootAt : r.root = some id := rootAt
    cases Option.some.inj (rootAt.symm.trans root)
    exact (List.getElem?_eq_some_iff.mp body).1
  obtain ⟨_,stored,slots,names⟩ := storage x e start room stable post inside nodes
  rw [← frame] at stored
  have bodies : h.bodies = r.program.bodies := by rw [frame]
  have members : h.members = r.program.members := by rw [frame]
  have patterns : h.patterns = r.program.patterns := by rw [frame]
  have rows : h.rows = r.program.rows := by rw [frame]
  have links : h.links = r.program.links := by rw [frame]
  have spelled : h.names = l.program.names := by rw [frame]; exact stable.names
  have long : h.nodes.val.length = r.program.nodes.val.length + 1 := by rw [nodes]; simp
  have part_ : ∀ j, Lives h j → Lives r.program j := by
    intro j hit
    cases hit with
    | root => exact .root
    | clause one two three =>
      rw [bodies] at one
      rw [members] at three
      exact .clause one two three
  have shown : Presents t g {r with scopes := u, program := h} p.worksheet :=
    moved (a := {r with scopes := u}) (ns := h.nodes) (ls := h.levels)
      (by
        change h = {r.program with nodes := h.nodes, levels := h.levels}
        have : h.levels = r.program.levels := by rw [frame]
        rw [this]
        exact frame) rfl rfl rfl rfl
      (fun k y read => by
        rw [nodes,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]
        exact read) drawn
  have blank : ∃ u, h.patterns.val[0]? = some u ∧ u.val = [] := by
    obtain ⟨u,zero,nil⟩ := e.blank
    obtain ⟨more,eq⟩ := post.grown
    refine ⟨u,?_,nil⟩
    rw [patterns,← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp zero).1]
    exact zero
  have direct : ∀ a ∈ h.bodies.val, a.pending = false := by
    intro a mem
    rw [bodies] at mem
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨a0,read,_,_,eq⟩ := same_shell stable get
    rw [eq]
    have image := SourceImage.no_table_image x.read blank_fits x.load
    exact ((Configured.Unloaded.layout x.read blank_fits x.load image (.inl rfl)).2.2.2.2.2 a0
      (List.mem_of_getElem? read)).1
  have units : HostRules.nodeUnits h = HostRules.nodeUnits r.program + 1 := by
    simp only [HostRules.nodeUnits,bodies,members,patterns,long]
    omega
  have edges : HostRules.linkUnits h = HostRules.linkUnits r.program + 1 := by
    simp only [HostRules.linkUnits,members,rows,patterns,links,long]
    omega
  have bound : price p.worksheet + 2 ≤ 2100000 ∧
      3 * (price p.worksheet + 2) + 3 ≤ HostRules.linkUnits h * 1024 + 16384 := by
    obtain ⟨program,plan⟩ := e.plan
    have narrow := e.narrow
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,content⟩ := shown
    clear drawn post stored
    generalize p.worksheet = w at content plan narrow ⊢
    cases w with
    | Literal v => exact ⟨by simp [price],by simp only [price]; omega⟩
    | Application w =>
      obtain ⟨_,_,_,_,params,_,_,_,args,ns,_,_,_,_,_,_,_,_,_,_,_,head,binders,_,_,_,_,_,_,argsAt,
        each⟩ := content
      have few := narrow w rfl
      have small : w.arguments.val.length ≤ 4096 := by
        cases program with
        | Literal => exact plan.elim
        | Call => exact plan.1.source.size
      have one : params.val.length ≤ (h.patterns.val.map fun v => v.val.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨params,List.mem_of_getElem? head,rfl⟩)
      have two : ns.val.length ≤ (h.rows.val.map fun v => v.val.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨ns,List.mem_of_getElem? argsAt,rfl⟩)
      rw [binders.length_eq] at one
      rw [each.length_eq] at two
      simp only [price,HostRules.linkUnits]
      exact ⟨by omega,by omega⟩
  have nodes_ := post.nodes
  have links_ := post.links
  refine admitted (Q := Lives h) (n := price p.worksheet + 2) (by rw [bodies]; exact stored) flat'
    direct (by simpa only [Admit.Walk.total,bodies] using names)
    (by rw [spelled]; exact source_words x) (by rw [patterns]; exact slots) (by omega) ?_ ?_ ?_
    (by omega) (by omega) (by omega) (by omega) run
  · intro c wired
    have one : Has h c (Lives h) (.Body 0#usize) 7 (price p.worksheet) :=
      presented_has (a := {r with scopes := u, program := h}) wired shown root blank
        (by intro y read; rw [bodies] at read; exact post.kind y read) .root
        (fun _ _ _ one two three => .clause one two three)
    exact (wired.block hit rfl one).mono le_rfl (by omega)
  · intro j part
    obtain ⟨a,ps,row,read,kind,arms,props,params,modest,out⟩ :=
      (sober e stable root post (part_ j part)).parts
    exact ⟨a,ps,row,by rw [bodies]; exact read,kind,arms,props,by rw [patterns]; exact params,modest,
      by obtain ⟨v,at_,eq⟩ := out; exact ⟨v,by rw [rows]; exact at_,eq⟩⟩
  · intro j k x y one two readX readY same
    rw [bodies] at readX readY
    exact post.apart j k x y (part_ j one) (part_ k two) readX readY same

end RustM4.Sheet.SourceSheetPrograms
