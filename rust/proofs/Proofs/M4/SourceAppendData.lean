import Proofs.M4.AbsentData
import Proofs.M4.HostWords
import Proofs.M4.ScopeAddresses

/-! Address bounds for an append into a populated arena. The existing
prefix, translated document and projection helpers have different sources
of bounds. Earlier reads need no spelling witness. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Lowering Configured.Absent

namespace SourceAppendData

open Host

variable {g h : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner : graph.Instance} {tree : raw.Tree} {n m : graph.Names}

-- The declaration pass can reuse a spelling or append one. Track the
-- earlier words directly, independently of property counts on old bodies.
private theorem pushed {v w c} (push : alloc.vec.Vec.push n.words w = .ok v) :
    Words.Embeds n ⟨c,v⟩ := by
  intro i word prior
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp prior
  exact Option.map_eq_some_iff.mpr ⟨x,Keeps.append _ (Host.pushedAny push) _ _ hit,rfl⟩

private theorem part {span key} (call : lower.Region.part r span text n = .ok (key,m)) :
    Words.Embeds n m := by
  unfold lower.Region.part at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some s =>
    change graph.Names.intern n s = .ok (key,m) at call
    unfold graph.Names.intern at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨⟨_,fresh⟩,_⟩,_,call⟩ := returned call
    cases fresh with
    | false =>
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact fun _ _ h => h
    | true =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,push,call⟩ := returned call
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact pushed push

private theorem holder {unit serial key}
    (call : graph.Names.synthetic n unit serial true = .ok (key,m)) : Words.Embeds n m := by
  unfold graph.Names.synthetic at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨⟨_,fresh⟩,_⟩,_,call⟩ := returned call
  cases fresh with
  | false =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact fun _ _ h => h
  | true =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact pushed push

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) :
    Words.Embeds g.names h.names := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl _
  | cons p tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,bind,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    unfold lower.Region.binding at bind
    obtain ⟨⟨_,_⟩,_,bind⟩ := returned bind
    obtain ⟨⟨_,_⟩,nameAt,bind⟩ := returned bind
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective bind)
    exact (part nameAt).trans (ih more call)

private theorem unpackNames {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Words.Embeds g.names h.names := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,collect,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  rw [Vocabulary.signature call,Vocabulary.signature first]
  exact captures (rest_start _) collect

private theorem expressionNames {term site id}
    (call : graph.Graph.expression g term site = .ok (id,h)) : h.names = g.names := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem singleNames {id row} (call : graph.Graph.single g id = .ok (row,h)) :
    h.names = g.names := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem projections {source sigId} {it : Cursor raw.Pattern} {xs}
    (rest : Rest it.iter xs) (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner source text g sigId = .ok h) :
    Words.Embeds g.names h.names := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,nameAt,call⟩ := returned call
    obtain ⟨⟨_,_⟩,helper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨_,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨_,_⟩,binding,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    obtain ⟨⟨_,_⟩,wrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    rw [List.length_cons] at bound
    have later := ih (it := j) more (by omega) call
    rw [Vocabulary.property stored,Vocabulary.edited wrapper,singleNames rows,
      expressionNames invoke,singleNames args,expressionNames arg,expressionNames callee,
      Vocabulary.slot projection,Vocabulary.edited binding,singleNames bundle,
      expressionNames value,Vocabulary.slot helper] at later
    exact (part nameAt).trans later

private theorem assignmentNames {source} {ps : Slice raw.Pattern}
    (call : lower.Region.assignment r owner source ps text g = .ok h) :
    Words.Embeds g.names h.names := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact (unpackNames first).trans (projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    (rest_start _) (by simp) call)

private theorem armNames {it : Iter raw.Clause} {xs family} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g family = .ok h) : h.names = g.names := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    rfl
  | cons c tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨_,_⟩,group,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    rw [ih more call,Vocabulary.edited group,Vocabulary.edited branch]

private theorem familyNames {cs} (call : lower.Region.family r owner cs text g = .ok h) :
    Words.Embeds g.names h.names := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,nameAt,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      rw [Vocabulary.property stored]
      rw [Vocabulary.edited edit] at nameAt
      exact part nameAt
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,branches,call⟩ := returned call
    obtain ⟨⟨_,_⟩,nameAt,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    rw [Vocabulary.property stored]
    rw [armNames (rest_start _) branches,Vocabulary.slot slot] at nameAt
    exact part nameAt

private theorem memberNames {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) :
    Words.Embeds g.names h.names := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,_⟩,nameAt,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      have later := ih more call
      rw [Vocabulary.property stored] at later
      exact (part nameAt).trans later
    | Assignment =>
      obtain ⟨⟨_,_⟩,synthetic,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have later := (assignmentNames enter).trans (ih more call)
      rw [Vocabulary.property stored,Vocabulary.edited edit] at later
      exact (holder synthetic).trans later
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        exact (familyNames group).trans (ih more call)

private theorem declarationNames {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) : Words.Embeds g.names h.names := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons s ss ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact (memberNames (iterates s.declarations) step).trans (ih (it := j) more (by omega) call)

private theorem earlierTerm {z : graph.Term} (names : Words.Embeds g.names h.names)
    (bodies : g.bodies.val.length ≤ h.bodies.val.length)
    (nodes : g.nodes.val.length ≤ h.nodes.val.length)
    (rows : g.rows.val.length ≤ h.rows.val.length)
    (links : g.links.val.length ≤ h.links.val.length)
    (valid : Storage.TermAddress g g.bodies.val.length z) :
    Storage.TermAddress h h.bodies.val.length z := by
  have word (i : graph.Name) (low : i.val < g.names.words.val.length) :
      i.val < h.names.words.val.length :=
    SourceImage.spelling (names i (Words.label g.names.words.val[i.val]) (by simp [Words.Spells,low]))
  cases valid with
  | hole => exact .hole
  | grace low => exact .grace (low.trans_le nodes)
  | ordinary ok =>
    apply Storage.TermAddress.ordinary
    cases z with
    | Text i _ | Read i | Parameter i => exact word i ok
    | Block => exact Nat.lt_of_lt_of_le ok bodies
    | List | Capture => exact Nat.lt_of_lt_of_le ok rows
    | Call | Select => exact ⟨ok.1.trans_le nodes,ok.2.trans_le rows⟩
    | Unary | Spread => exact Nat.lt_of_lt_of_le ok nodes
    | Binary => exact ⟨ok.1.trans_le nodes,ok.2.trans_le nodes⟩
    | Comparison => exact ⟨ok.1.trans_le nodes,ok.2.trans_le links⟩
    | Dot _ i _ _ _ =>
      exact ⟨ok.1.trans_le nodes,word i ok.2.1,ok.2.2.1.trans_le nodes,
        fun r hit => (ok.2.2.2 r hit).trans_le rows⟩
    | _ => exact ok

-- Look up a pre-declaration entry in the final table. Its physical
-- index selects either an earlier value or the translated interval.
private theorem classify {α : Type} {old mid out : List α} {base : Usize} {count : Nat}
    {ok : α → Prop} {x : α} (sectionAt : SourceImage.Interval base count out ok)
    (size : mid.length = old.length + count) (before : Keeps old out) (after : Keeps mid out)
    (offset : base.val = old.length) (mem : x ∈ mid) : x ∈ old ∨ ok x := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have hit := after i x get
  by_cases prior : i < old.length
  · have same := before _ _ (List.getElem?_eq_getElem prior)
    cases Option.some.inj (hit.symm.trans same)
    exact .inl (List.getElem_mem prior)
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  right
  apply sectionAt (i - old.length) (by omega) x
  rwa [offset,Nat.add_sub_of_le (Nat.le_of_not_gt prior)]

end SourceAppendData

open SourceAppendData

theorem source_append_data {unit : graph.Unit} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {g h : graph.Graph}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (old : Ownership.Edges g)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (linked : CoreView.Linked (Lowering.baseOf unit g) t d h) : Data h := by
  have sections : SourceImage.Sections (baseOf unit g) t d h := ⟨linked.tables,linked.shells⟩
  have edges := sections.edges read
  obtain ⟨keepNodes,_,ys,chains,pairs⟩ := appended_arrays index fit.tables call
  have width : h.links.val.length = g.links.val.length + d.tree.links.val.length := by
    rw [chains,List.length_append,←pairs.length_eq]
  obtain ⟨a,prior,_,_,names,_,count,_,_,_,_,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have later := Growth.owners rest (by simp [enumerated]) pass
  have words := names.trans (declarationNames rest (by simp [enumerated]) pass)
  have nodes := (Nat.le.intro sizes.nodes.symm).trans later.adds.nodes
  have rows := (Nat.le.intro sizes.rows.symm).trans later.adds.rows
  have bodies := (Nat.le.intro count.symm).trans later.adds.bodies
  constructor
  · intro e mem
    rcases later.adds.terms e mem with saved | extra
    · rcases classify edges.nodes sizes.nodes keepNodes later.adds.preserved rfl saved with seen | src
      · rcases old.termsAt e seen with valid | ⟨key,bare⟩
        · exact .inl (earlierTerm words bodies nodes rows (Nat.le.intro width.symm) valid)
        rw [bare]
        exact .inr .read
      exact .inl src
    exact .inr extra
  · intro v mem
    rcases later.adds.items v mem with saved | extra
    · have kept := prior.rows.trans later.adds.original
      rcases classify edges.rows sizes.rows kept later.adds.original rfl saved with seen | src
      · exact fun x hit => (old.rows v seen x hit).trans_le nodes
      exact src
    exact extra
  intro v mem
  rcases classify edges.links width (Keeps.append ys chains) (Keeps.refl _) rfl mem with seen | src
  · exact fun l hit => (old.chains v seen l hit).trans_le nodes
  exact src

end RustM4.SourceAdmission
