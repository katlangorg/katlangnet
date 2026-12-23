import Proofs.Fragment.Collectors
import Proofs.SourceFacts

/-! Induction step for the checked signature pass, including the first collecting binder and any excess ones. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {text : Text}

variable {id : raw.Patterns} {v : Vec raw.Pattern} {t : raw.Tree} {idx count : Usize}
  {a : raw.Pattern} {ps : List syntax.Parameter} {x : syntax.Parameter} {h : Inspection}
  {rs us : List raw.Pattern}

def seen (ps : List syntax.Parameter) := decide (0 < collectors ps)
def excess (ps : List syntax.Parameter) := decide (1 < collectors ps)

theorem oneBinder (numbers : Slice decimal.Magnitude)
    (known : ReadingHead text ps h) (root : id = h.root) (collected : h.excess = excess ps)
    (atPos : t.patterns.val[id.val]? = some v) (table : v.val = rs ++ a::us)
    (index : idx.val = rs.length) (more : idx.val < count.val)
    (args : Parameter a x) (word : NameAt text x.name)
    (miss : ident text x.name ∉ names text ps) (len : text.val.length ≤ 4096)
    (bound : ps.length < 4096) :
    ∃ r t' w b,
      parser.signatures.Head.level_loop h text numbers t id count idx (seen ps) =
        parser.signatures.Head.level_loop r text numbers t' id count (inc idx) (seen (ps++[x])) ∧
      ReadingHead text (ps++[x]) r ∧ id = r.root ∧ r.excess = excess (ps++[x]) ∧
      t' = {t with patterns := t'.patterns} ∧ t'.patterns.val.length = t.patterns.val.length ∧
      t'.patterns.val[id.val]? = some w ∧ w.val = rs ++ b::us ∧ Parameter b (promoted ps x) := by
  have pos : v.val[idx.val]? = some a := by simp [index,table]
  have lt : idx < count := by exact more
  rw [parser.signatures.Head.level_loop,ite_eq_left lt,selected atPos pos]
  cases args with
  | @fixed s =>
    obtain ⟨r,get,ok,base,error⟩ :=
      inspect known word miss len bound .Fixed (by simp)
    have count' : collectors (ps ++ [⟨s,false⟩]) = collectors ps := by simp [collectors]
    refine ⟨r,t,v,.Bind ⟨s,.Fixed⟩,?_,ok,root.trans base.symm,?_,rfl,rfl,atPos,table,?_⟩
    · simp [selected atPos pos,←root,parser.signatures.Head.item,get,seen,count',lift,inc]
    · simp [error,collected,excess,count']
    simp [promoted]
    exact .fixed
  | @collect s star =>
    have count' : collectors (ps ++ [⟨s,true⟩]) = collectors ps + 1 := by simp [collectors]
    have yes' : seen (ps ++ [⟨s,true⟩]) = true := by simp [seen,count']
    by_cases earlier : 0 < collectors ps
    · let b : raw.Binding := ⟨s,.Fixed⟩
      let w := write v idx (.Bind b)
      let t' := withParams t id w
      have slot : t'.patterns.val[id.val]? = some w := Arena.written atPos _
      have updateSite : w.val[idx.val]? = some (.Bind b) := Arena.written pos _
      have shape : w.val = rs ++ .Bind b::us := by
        rw [show w = write v idx (.Bind b) by rfl,write_val,table,index,List.set_append_right _ _ le_rfl]
        simp
      obtain ⟨r,get,ok,base,error⟩ :=
        inspect known.excess word miss len bound .Fixed (by simp)
      refine ⟨r,t',w,.Bind b,?_,ok,root.trans base.symm,?_,rfl,?_,slot,shape,?_⟩
      · have rebound : raw.Tree.rebind t id idx b = .ok t' := rebind atPos pos b
        have second := selected slot updateSite
        simp only [b] at rebound second
        have yes : seen ps = true := by simp [seen,earlier]
        simp only [←root] at get
        simp [yes,rebound,second,←root,parser.signatures.Head.item,get,yes',lift,inc]
      · simp [error,excess,count',earlier]
      · simp [t',withParams,write_val]
      simp [promoted,earlier,b]
      exact .fixed
    obtain ⟨r,get,ok,base,error⟩ :=
      inspect known word miss len bound (.Collect star) (by simp)
    refine ⟨r,t,v,.Bind ⟨s,.Collect star⟩,?_,ok,root.trans base.symm,?_,rfl,rfl,atPos,table,?_⟩
    · have no : seen ps = false := by simp [seen,earlier]
      simp [no,selected atPos pos,←root,parser.signatures.Head.item,get,yes',lift,inc]
    · have zero : collectors ps = 0 := by omega
      simp [error,collected,excess,count',zero]
    simp [promoted,earlier]
    exact .collect

end

/-! The checked loop visits each flat pattern once. Every repeated collector after the first is repaired, and the original parameter names remain distinct. -/

section

variable {q : Parser} {text : Text}

variable {id : raw.Patterns} {v : Vec raw.Pattern} {t : raw.Tree} {idx count : Usize}
  {ps us : List syntax.Parameter} {h : Inspection} {rs as' : List raw.Pattern}

def Same (t q : raw.Tree) :=
  q = {t with patterns := q.patterns} ∧ q.patterns.val.length = t.patterns.val.length

theorem finishLevel (numbers : Slice decimal.Magnitude)
    (len : text.val.length ≤ 4096) (known : ReadingHead text ps h)
    (root : id = h.root) (collected : h.excess = excess ps)
    (atPos : t.patterns.val[id.val]? = some v) (table : v.val = rs ++ as')
    (index : idx.val = rs.length) (total : count.val = v.val.length)
    (earlier : List.Forall₂ Parameter rs (recovered false ps))
    (rest : List.Forall₂ Parameter as' us) (bounded : (ps++us).length ≤ 4096)
    (words : Elab.WellNamed text us) (unique : (names text (ps++us)).Nodup) :
    ∃ r q, parser.signatures.Head.level_loop h text numbers t id count idx (seen ps) = .ok (r,q) ∧
      ReadingHead text (ps++us) r ∧ r.excess = excess (ps++us) ∧
      Same t q ∧ Formals q id (recovered false (ps ++ us)) := by
  induction rest generalizing t v rs idx ps h with
  | nil =>
    simp only [List.append_nil] at table ⊢
    have eq : idx.val = count.val := by rw [total,table,index]
    refine ⟨h,t,?_,known,collected,⟨rfl,rfl⟩,v,atPos,?_⟩
    · rw [parser.signatures.Head.level_loop]
      simp [UScalar.lt_equiv,eq]
    rw [table];exact earlier
  | @cons a x as' us first rest ih =>
    have fit : idx.val < count.val := by simp [total,table,index]
    have bound : ps.length < 4096 := by simp at bounded;omega
    have miss : ident text x.name ∉ names text ps := by
      simp only [names,List.map_append,List.map_cons,List.nodup_append] at unique
      exact fun mem => unique.2.2 _ mem _ (List.mem_cons_self ..) rfl
    obtain ⟨r,q,w,b,eq,next,key,stored,same,height,slot,row,item⟩ :=
      oneBinder numbers known root collected atPos table index fit first
        (words x (by simp)) miss len bound
    have more : List.Forall₂ Parameter (rs++[b]) (recovered false (ps++[x])) := by
      rw [promoted_last]
      exact snocPair earlier item
    have step : (inc idx).val = (rs++[b]).length := by
      have max := v.property
      rw [inc_val idx (by omega),index];simp
    obtain ⟨z,f,run,final,last,link,out⟩ := ih next key stored slot
      (by simpa using row) step (by simp [total,table,row]) more
      (by simpa using bounded) (fun y mem => words y (List.mem_cons_of_mem _ mem))
      (by simpa using unique)
    have end' : Same t f := by
      obtain ⟨form,countEq⟩ := link
      refine ⟨?_,countEq.trans height⟩
      conv => lhs;rw [form,same]
    exact ⟨z,f,eq.trans run,by simpa using final,by simpa using last,end',
      by simpa using out⟩

end

/-! For the old grammar, level traversal and collector recovery both finish. There is precisely one diagnostic on excess collecting binders. -/

section

variable {m q : Parser} {text : Text}

open parser.signatures diagnostics

variable {id : raw.Patterns} {ps : List syntax.Parameter} {t : raw.Tree} {v : Vec raw.Pattern}
  {ns : Vec decimal.Magnitude} {cap : Nat}

def stampHead (id : raw.Patterns) (count : Usize) : Inspection :=
  ⟨id,⟨true,false,false,count != 0#usize,none⟩,
    ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩,Names.blank,alloc.vec.Vec.new _,false,false,false⟩

theorem singleLevel (len : text.val.length ≤ 4096) (formals : Formals t id ps)
    (words : Elab.WellNamed text ps) (unique : (names text ps).Nodup) (bound : ps.length ≤ 4096)
    (ns : Vec decimal.Magnitude) :
    ∃ n r q, raw.Tree.arity t id = .ok n ∧
      parser.signatures.Head.new id n = .ok (stampHead id n) ∧
      parser.signatures.Head.level (stampHead id n) text ns.deref t id = .ok (r,q) ∧
      ReadingHead text ps r ∧ r.excess = excess ps ∧ Same t q ∧
      Formals q id (recovered false ps) := by
  obtain ⟨v,get,all⟩ := formals
  let n := alloc.vec.Vec.len v
  have arity : raw.Tree.arity t id = .ok n := by
    simp [raw.Tree.arity,raw.Tree.pattern_list,readAt,get,n,eqval]
  let start := stampHead id n
  obtain ⟨b,put,eq⟩ := RustM2.push start.shape.symbols n (by
    have := RustM2.room;simp [start,stampHead];omega)
  let h := {start with shape := {start.shape with symbols := b}}
  have ok : ReadingHead text [] h :=
    ⟨rfl,Names.empty,.nil,by simp [h,eq,start,stampHead],rfl,rfl,rfl⟩
  obtain ⟨r,q,step,out,mc,link,saved⟩ := finishLevel (idx := 0#usize) (count := n) ns.deref len
    ok (id := id) rfl rfl get (rs := []) rfl (by simp) (by simp [n])
    .nil all bound words unique
  refine ⟨n,r,q,arity,by simp [parser.signatures.Head.new,catalog.Catalog.new,
    catalog.Key.new,stampHead,Names.blank],?_,out,mc,link,saved⟩
  have seenNone : seen [] = false := rfl
  rw [seenNone] at step
  unfold parser.signatures.Head.level
  rw [arity]
  dsimp only [start] at put
  simp only [bind_ok,put]
  exact step

def headErrors (ps : List syntax.Parameter) (s : Span) :=
  if 1 < collectors ps then [Fault .MultipleCollectors s] else []

theorem signature (len : text.val.length ≤ 4096) (formals : Formals m.tree id ps)
    (last : m.tree.patterns.val.length = id.val+1)
    (words : Elab.WellNamed text ps) (unique : (names text ps).Nodup)
    (bound : ps.length ≤ 4096) (live : m.input.stopped = false)
    (quiet : Retains m.input.notes [] cap) (s : Span) :
    ∃ facts key t n, parser.signatures.Parser.signature m text id s =
      .ok ((facts,key),{m with input := {m.input with notes := n},tree := t}) ∧
      facts.ordinary = true ∧ Same m.tree t ∧ Formals t id (recovered false ps) ∧
      Retains n (headErrors ps s) cap := by
  obtain ⟨count,r,t,arity,start,level,known,mc,link,saved⟩ :=
    singleLevel len formals words unique bound m.numbers
  have run : parser.signatures.Parser.signature_loop0 m.tree m.numbers text (stampHead id count) id =
      .ok (t.nodes,t.bundles,t.links,t.bodies,t.patterns,t.groups,r) := by
    have le : id.val < Usize.max := by have := m.tree.patterns.property;omega
    have stop : ¬ inc id < alloc.vec.Vec.len t.patterns := by
      simp [UScalar.lt_equiv,inc_val _ le,link.2,last]
    rw [parser.signatures.Parser.signature_loop0]
    simp [UScalar.lt_equiv,last,level,lift,←inc.eq_def]
    rw [parser.signatures.Parser.signature_loop0,ite_eq_right stop]
  rw [parser.signatures.Parser.signature,arity]
  by_cases bad : 1 < collectors ps
  · obtain ⟨bag,add,history⟩ := Recovery.error (r := m.input) quiet (by
      have := RustM2.room;simp;omega) .MultipleCollectors s
    exact ⟨r.facts,r.shape,t,bag,by simp [start,run,mc,excess,bad,known.metaOk,add],
      known.ordinary,link,saved,by simpa [reports,live,headErrors,bad,report,Fault] using history⟩
  exact ⟨r.facts,r.shape,t,m.input.notes,by
    simp [start,run,mc,excess,bad,known.metaOk,known.noRepeated],
    known.ordinary,link,saved,by simpa [headErrors,bad] using quiet⟩

end

end RustM3.Fragment
