import Proofs.M4.SourceSheetResolutionPasses

/-! Exact scope of the dictionary obstruction. The presentation reads
the earlier graph only to compare the names of formals with uses. The
declaration spelling is read from the final program. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {t : Text} {p : Parsed} {g h : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s r : Analysis}

/-- Only words at formal parameter spans are required. No index
agreement, unique allocation or other table is part of this test. -/
def Dictionary (t : Text) (g : graph.Graph) : syntax.Worksheet → Prop
  | .Literal _ => True
  | .Application w => ∀ z ∈ w.parameters.val, ∃ i, Word t g i z.name

theorem necessary {w} (drawn : Presents t g r w) : Dictionary t g w := by
  cases w with
  | Literal => trivial
  | Application w =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,content⟩ := drawn
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pairs,_⟩ := content
    intro z mem
    obtain ⟨_,_,b,_,_,title,_⟩ := partner pairs z mem
    exact ⟨b.name,title⟩

theorem needed (post : Solved t g l r p.worksheet) : Dictionary t g p.worksheet :=
  necessary post.drawn.choose_spec

private theorem requested {w : syntax.Application} (dict : Dictionary t g (.Application w))
    (keys : Words.Identifies l.program.names) (keep : Words.Embeds g.names l.program.names)
    (fromOld : Words.Embeds h.names l.program.names)
    {ps : List graph.Pattern} (pairs : List.Forall₂ (Binder t h) ps w.parameters.val) :
    List.Forall₂ (Binder t g) ps w.parameters.val := by
  have move : ∀ ws ps, List.Forall₂ (Binder t h) ps ws →
      (∀ z ∈ ws, ∃ i, Word t g i z.name) → List.Forall₂ (Binder t g) ps ws := by
    intro ws ps h
    induction h with
    | nil => exact fun _ => .nil
    | cons h _ ih =>
      intro all
      obtain ⟨b,kind,site,spelling,mode⟩ := h
      obtain ⟨i,title⟩ := all _ List.mem_cons_self
      have eq := (keys _ _ _ _ (keep _ _ title) (fromOld _ _ spelling)).mpr rfl
      exact .cons ⟨b,kind,site,eq ▸ title,mode⟩ (ih fun z mem => all z (List.mem_cons_of_mem _ mem))
  exact move _ _ pairs dict

private theorem argument {n member w} (expr : Expr t h r member true n w) :
    Expr t g r member true n w := by
  obtain ⟨e,get,site,leaf⟩ := expr
  refine ⟨e,get,site,?_⟩
  generalize e.term = term at leaf ⊢
  generalize w.term = raw at leaf ⊢
  cases leaf with
  | constant lit => exact .constant lit
  | nested target bundle => exact .nested target bundle

private theorem supply {n member w} (slot : Supply t h r member n w) :
    Supply t g r member n w := by
  unfold Supply at slot ⊢
  split at slot
  · next yes =>
    obtain ⟨e,i,s,get,form,inner⟩ := slot
    rw [ite_eq_left yes]
    exact ⟨e,i,s,get,form,argument inner⟩
  next no => rw [ite_eq_right no]; exact argument slot

private theorem body {n member} {w : syntax.Application}
    (plan : ∃ program, Elab.Prepared t (.Application w) program)
    (dict : Dictionary t g (.Application w)) (keys : Words.Identifies l.program.names)
    (keep : Words.Embeds g.names l.program.names)
    (fromOld : Words.Embeds h.names l.program.names) (expr : Expr t h r member false n w.body) :
    Expr t g r member false n w.body := by
  obtain ⟨e,get,site,leaf⟩ := expr
  refine ⟨e,get,site,?_⟩
  generalize e.term = term at leaf ⊢
  generalize raw : w.body.term = term' at leaf ⊢
  cases leaf with
  | constant lit => exact .constant lit
  | @read k s use =>
    obtain ⟨program,plan⟩ := plan
    cases program with
    | Literal => exact plan.elim
    | Call =>
    obtain ⟨ready,_⟩ := plan
    obtain ⟨z,mem,same⟩ := List.mem_map.mp (ready.closed.bound s raw)
    obtain ⟨p,proc,i,x,level,hit,atP,atB,origin,read,form,word,rest⟩ := use
    obtain ⟨j,title⟩ := dict z mem
    have spelling : Word t l.program j z.name := keep _ _ title
    have actual : Word t l.program k s := fromOld _ _ word
    have valid := ready.source.body
    rw [raw] at valid
    have eq := (Word.equal keys spelling actual (ready.source.parameters z mem) valid).mpr same
    exact .read ⟨p,proc,i,x,level,hit,atP,atB,origin,read,form,
      by rw [←eq]; exact (show Word t g j s from by
        unfold Word
        rw [←(keys _ _ _ _ spelling actual).mp eq]
        exact title),rest⟩

theorem rebase {w} (plan : ∃ program, Elab.Prepared t w program)
    (dict : Dictionary t g w) (keys : Words.Identifies l.program.names)
    (keep : Words.Embeds g.names l.program.names)
    (fromOld : Words.Embeds h.names l.program.names) (published : Words.Embeds l.program.names r.program.names)
    (drawn : Presents t h r w) :
    Presents t g r w := by
  obtain ⟨_,id,root,ps,row,hit,at_,clear,opens,head,nil,out,content⟩ := drawn
  refine ⟨keep.trans published,id,root,ps,row,hit,at_,clear,opens,head,nil,out,?_⟩
  cases w with
  | Literal => exact content
  | Application w =>
    obtain ⟨m,props,p,proc,params,item,call,callee,args,nodes,member,get,site,spelling,mark,
      kind,pend,block,none_,empty,mod,bound,pairs,output,expr,atCall,whereAt,form,target,atArgs,
      slots⟩ := content
    exact ⟨m,props,p,proc,params,item,call,callee,args,nodes,member,get,site,spelling,mark,
      kind,pend,block,none_,empty,mod,bound,requested dict keys keep fromOld pairs,output,
      body plan dict keys keep fromOld expr,atCall,whereAt,form,target,atArgs,slots.imp fun _ _ => supply⟩

theorem source_dictionary (source : Scene t g 0#usize x row c p.worksheet) :
    Dictionary t g p.worksheet := by
  generalize p.worksheet = w at source ⊢
  cases source with
  | literal => trivial
  | call _ _ clause =>
    intro z mem
    obtain ⟨_,_,b,_,_,title,_⟩ := partner clause.head.binders z mem
    exact ⟨b.name,title⟩

/-- No hypothesis about any pass. On an actual return the auxiliary
graph contributes exactly the parameter spellings. -/
theorem dictionary_iff (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) :
    Solved t g l r p.worksheet ↔ Dictionary t g p.worksheet ∧ Solved t l.program l r p.worksheet := by
  obtain ⟨_,read,call,load⟩ := entry.acquired
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,keys⟩ :=
    SourceImage.no_table_image read blank_fits call
  have keep := load.keep.2.2.2.2.2.2.1
  have same := Words.Embeds.refl l.program.names
  constructor
  · intro solved
    obtain ⟨u,seen⟩ := solved.drawn
    have stable := (spine start run).1.stable
    have published : Words.Embeds l.program.names r.program.names := by
      rw [stable.names]; exact same
    have drawn := rebase (r := {r with scopes := u}) load.plan (source_dictionary load.scene)
      keys same keep published seen
    exact ⟨needed solved,{solved with drawn := ⟨u,drawn⟩}⟩
  rintro ⟨dict,solved⟩
  obtain ⟨u,seen⟩ := solved.drawn
  exact {solved with drawn := ⟨u,rebase load.plan dict keys keep same seen.1 seen⟩}

/-- The actual return seen with its own dictionary. -/
theorem loaded_of (left : StagesLeft) (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) : Solved t l.program l r p.worksheet := by
  obtain ⟨d,read,call,load⟩ := entry.acquired
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,keys⟩ :=
    SourceImage.no_table_image read blank_fits call
  have keep : SourceImage.Preserved l.program l.program :=
    ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,
      Lowering.Keeps.refl _,Lowering.Keeps.refl _,Words.Embeds.refl _,rfl⟩
  have here : Entered t p l.program l x row c :=
    ⟨entry.input,entry.clean,d,read,call,{load with keys,keep}⟩
  exact on_source_of left ⟨_,_,_,_,_,_,_,_,_,here,start⟩ load.scene r run

/-- With the local pass obligations this reduces to just the dictionary. -/
theorem solved_iff (left : StagesLeft) (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) :
    Solved t g l r p.worksheet ↔ Dictionary t g p.worksheet := by
  rw [dictionary_iff entry start run, and_iff_left (loaded_of left entry start run)]

end RustM4.Sheet.SourceSheetResolution
