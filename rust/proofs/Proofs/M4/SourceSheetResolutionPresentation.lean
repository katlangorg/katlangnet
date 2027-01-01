import Proofs.M4.SourceSheetResolutionMoves

/-! Read back the source from local observations. The witness for the
scope field is the result of settlement itself. For the clause read it
is essential that its old head was registered before settlement. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {o : Opening} {r : Analysis} {u : Move} {a : Settled o}
  {d : Cast} {i : graph.Node}

private theorem atom {x y : graph.Expression} {v} (h : Moved u.node u.row x y)
    (literal : Atom x.term v) : Atom y.term v := by
  have shape := h.shape
  generalize x.term = t at literal shape
  cases literal with
  | empty => change y.term = .Empty at shape; rw [shape]; exact .empty
  | boolean b => change y.term = .Boolean b at shape; rw [shape]; exact .boolean b

private theorem target (image : Printed o r u) (answers : Answers a) (facts : r.facts = a.f)
    (hd : o.c = some d) (member : r.program.members.val[d.member.val]? = some d.prop)
    {e n args} (get : o.l.program.nodes.val[i.val]? = some e) (call : e.term = .Call n args)
    (read : Reads o.l.program n d.prop.name) : Target r d.member (u.node n) := by
  have direct := answers.direct d hd i e n args get call read
  rw [←facts] at direct
  obtain ⟨⟨p,atP,src⟩,x,atX,term⟩ := image.direct _ _ _ read direct
  obtain ⟨ref,atR,res⟩ := direct
  exact ⟨d.prop,x,n,member,atX,term,p,ref,atP,src,atR,res⟩

private theorem inside (image : Printed o r u) (answers : Answers a) (facts : r.facts = a.f)
    (hd : o.c = some d) (member : r.program.members.val[d.member.val]? = some d.prop)
    {w} (h : Inner o.l.program d.prop.name i w) :
    Expr o.t o.g r d.member true (u.node i) w := by
  cases h with
  | constant get lit site =>
    obtain ⟨y,read,moved⟩ := image.moved.nodes _ _ get
    exact ⟨y,read,by rw [moved.extent]; exact site,.constant (atom moved lit)⟩
  | nested get call site read bundle =>
    obtain ⟨y,hit,moved⟩ := image.moved.nodes _ _ get
    refine ⟨y,hit,by rw [moved.extent]; exact site,?_⟩
    have form := moved.shape
    rw [call] at form
    simp only at form
    rw [form]
    exact .nested (target image answers facts hd member get call read) (image.moved.rows _ _ bundle)

private theorem supplies (image : Printed o r u) (answers : Answers a) (facts : r.facts = a.f)
    (hd : o.c = some d) (member : r.program.members.val[d.member.val]? = some d.prop)
    {ns ws} (h : List.Forall₂ (Slot o.l.program d.prop.name) ns ws) :
    List.Forall₂ (Supply o.t o.g r d.member) (ns.map u.node) ws := by
  induction h with
  | nil => exact .nil
  | cons first _ ih =>
    refine .cons ?_ ih
    cases first with
    | plain item => exact inside image answers facts hd member item
    | spread get form item =>
      obtain ⟨y,hit,moved⟩ := image.moved.nodes _ _ get
      have shape := moved.shape
      rw [form] at shape
      exact ⟨y,_,_,hit,shape,inside image answers facts hd member item⟩

private theorem item (image : Printed o r u) (answers : Answers a) (facts : r.facts = a.f)
    (scopes : r.scopes = a.u) (hd : o.c = some d)
    (member : r.program.members.val[d.member.val]? = some d.prop) {proc}
    (body : r.program.bodies.val[d.prop.body.val]? = some proc)
    (head : proc.parameters = d.proc.parameters) (old : Kept o.l.program r.program)
    (keep : SourceImage.Preserved o.g o.l.program) {w} (h : Item o.t o.g d.params d.item w) :
    Expr o.t o.g r d.member false (u.node d.item) w := by
  cases h with
  | constant get lit site =>
    obtain ⟨y,read,moved⟩ := image.moved.nodes _ _ (keep.1 _ _ get)
    exact ⟨y,read,by rw [moved.extent]; exact site,.constant (atom moved lit)⟩
  | @read x k _ _ _ _ get term site word mem kind eq =>
    obtain ⟨l,hit,atL,gate,entry⟩ := a.binding hd mem kind
    rw [eq] at entry
    have read : Reads o.l.program d.item k := ⟨x,keep.1 _ _ get,term⟩
    have param := answers.formal d hd k read ⟨_,entry⟩
    rw [←facts] at param
    obtain ⟨⟨p,atP,src⟩,y,atY,form⟩ := image.formal _ _ _ read param
    obtain ⟨_,hitY,moved⟩ := image.moved.nodes _ _ (keep.1 _ _ get)
    cases Option.some.inj (hitY.symm.trans atY)
    obtain ⟨ref,atR,res⟩ := param
    refine ⟨y,atY,by rw [moved.extent]; exact site,?_⟩
    rw [form]
    exact .read ⟨d.prop,proc,d.item,x,l,hit,member,body,⟨p,ref,atP,src,atR,res⟩,
      old.tables.1 _ _ (keep.1 _ _ get),term,word,by rwa [scopes],
      by simpa [Access.binderHead,gate,head,scopes] using entry⟩

private theorem application (image : Printed o r u) (answers : Answers a) (facts : r.facts = a.f)
    (scopes : r.scopes = a.u) (old : Kept o.l.program r.program)
    (keep : SourceImage.Preserved o.g o.l.program) (hd : o.c = some d)
    {w} (clause : Clause o.t o.g 0#usize i d w) :
    Application o.t o.g r d.member (u.node i) w := by
  have here := clause.keep keep
  have member : r.program.members.val[d.member.val]? = some d.prop := by
    rw [image.stable.members]; exact here.member
  obtain ⟨proc,body,kind,opens,out,formal,_⟩ := image.moved.bodies _ _ here.body
  have head := formal (.inl here.proc.kind)
  have shell := congrArg (fun xs : List graph.Algorithm => xs[d.prop.body.val]?) image.stable.fields
  simp only [List.getElem?_map,body,here.body,Option.map_some,Option.some.injEq] at shell
  have eq := congrArg graph.Algorithm.properties shell
  obtain ⟨ps,binders,list⟩ := here.head.read
  obtain ⟨e,get,call,site⟩ := here.call.row
  obtain ⟨x,hit,moved⟩ := image.moved.nodes _ _ get
  have form := moved.shape
  rw [call] at form
  obtain ⟨nodes,row,items⟩ := image.moved.rows _ _ here.call.args
  refine ⟨d.prop,proc,ps,u.node d.item,x,u.node d.callee,u.row d.args,nodes,member,body,
    here.site,?_,here.mark,kind.trans here.proc.kind,?_,?_,?_,?_,?_,?_,?_,?_,
    item image answers facts scopes hd member body head old keep clause.item,
    hit,by rw [moved.site]; exact site,form,?_,row,?_⟩
  · unfold Word; rw [image.stable.names]; exact here.word
  · exact (congrArg graph.Algorithm.pending shell).trans here.proc.pending
  · exact (congrArg graph.Algorithm.block shell).trans here.proc.block
  · change proc.properties = d.proc.properties at eq
    rw [eq,here.proc.members]
  · rw [opens]; exact image.moved.rows _ _ here.proc.opens
  · exact (congrArg graph.Algorithm.module shell).trans here.proc.module
  · rw [head]; exact old.tables.2 _ _ binders
  · rw [list]; exact clause.head.binders
  · rw [out]; exact image.moved.rows _ _ here.proc.output
  · exact target image answers facts hd member get call here.call.callee
  rw [items]; exact supplies image answers facts hd member here.call.each

theorem Printed.root (image : Printed o r u) :
    ∀ x, r.program.bodies.val[(0#usize : Usize).val]? = some x → x.kind = .Inferred := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have way := load.scene.route (k := Cast.key o.c 0#usize) (by intro _ eq; rw [eq]; rfl)
  obtain ⟨_,get,kind,_⟩ := image.moved.bodies 0#usize _ way.body
  intro x read
  cases Option.some.inj (get.symm.trans read)
  exact kind.trans way.kind

theorem Printed.present (image : Printed o r u) (answers : Answers a) (facts : r.facts = a.f)
    (scopes : r.scopes = a.u) (root : r.root = o.l.root) (old : Kept o.l.program r.program)
    (source : Scene o.t o.g 0#usize o.x o.row o.c o.p.worksheet) :
    Presents o.t o.g r o.p.worksheet := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have way := load.scene.route (k := Cast.key o.c 0#usize) (by intro _ eq; rw [eq]; rfl)
  obtain ⟨y,read,_,opens,out,_,empty⟩ := image.moved.bodies 0#usize _ way.body
  obtain ⟨ps,params,nil⟩ := empty rfl (by unfold Vacant; rw [way.head]; exact load.blank)
  obtain ⟨_,get,members,_,pend⟩ := same_shell image.stable read
  cases Option.some.inj (get.symm.trans way.body)
  refine ⟨?_,0#usize,y,ps,u.node o.row,root.trans load.root,read,pend.trans way.pending,
    ?_,params,nil,?_,?_⟩
  · rw [image.stable.names]
    exact load.keep.2.2.2.2.2.2.1
  · rw [opens]; exact image.moved.rows _ _ way.opens
  · rw [out]; exact image.moved.rows _ _ way.output
  generalize o.p.worksheet = w at source ⊢
  generalize hd : o.c = c at source
  cases source with
  | literal _ main node lit =>
    obtain ⟨z,hit,moved⟩ := image.moved.nodes _ _ (load.keep.1 _ _ node)
    exact ⟨by rw [members,main.members],z,hit,atom moved lit⟩
  | call _ main clause =>
    exact ⟨_,by rw [members,main.members],application image answers facts scopes old load.keep hd clause⟩

end RustM4.Sheet.SourceSheetResolution
