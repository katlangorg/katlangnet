import Proofs.M4.HeadStorage
import Relations.M4.Rebase

/-! Address arithmetic and source words in the extracted expression
lowering. In particular a reserved directive has exactly the ASCII
spelling of the keyword and an out-of-line dot keeps its fallback. -/

namespace RustM4.Words

open Aeneas.Std katlang_kernel RustM2

private theorem ascii_copy {it : Iter U8} {xs : List U8} (tail : Rest it xs)
    (v : Vec U16) (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ r, graph.Names.ascii_loop it v = .ok r ∧
      r.val = v.val ++ xs.map core.convert.num.FromU16U8.from := by
  induction xs generalizing it v with
  | nil =>
    rw [graph.Names.ascii_loop,exhausted tail]
    exact ⟨v,by simp,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨w,add,eq⟩ := RustM2.push v (core.convert.num.FromU16U8.from x) (by omega)
    obtain ⟨r,run,final⟩ := ih rest w (by simp [eq];omega)
    rw [graph.Names.ascii_loop,get]
    exact ⟨r,by simp [lift,add,run],by simp [final,eq]⟩

theorem ascii {x : graph.Names} (words : Indexed x)
    (room : x.words.val.length < Usize.max) (a : Slice U8) :
    ∃ i y, graph.Names.ascii x a = .ok (i,y) ∧
      Inserted x y i (.text (a.val.map core.convert.num.FromU16U8.from)) := by
  obtain ⟨r,get,eq⟩ := ascii_copy (rest_start a) (alloc.vec.Vec.new _) (by simp)
  obtain ⟨i,y,write,ok⟩ := intern words room (alloc.vec.Vec.deref r)
  refine ⟨i,y,?_,by simpa [eq] using ok⟩
  simp [graph.Names.ascii,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    get,write]

end RustM4.Words

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2 Words

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {p : raw.Form}
  {q : graph.Term} {x y : graph.Names}

theorem shared {b i j k l : Usize} (a : Edge b i k) (s : Edge b j l) :
    i = j ↔ k = l := by
  unfold Edge at a s
  rw [UScalar.eq_equiv,UScalar.eq_equiv,a,s,Nat.add_right_inj]

theorem Image.later (h : Image r t d x p q) (e : Embeds x y) : Image r t d y p q := by
  cases h with
  | number get bound record => exact .number get bound record
  | string s => exact .string (e _ _ s)
  | resolve s => exact .resolve (e _ _ s)
  | load s => exact .load (e _ _ s)
  | dot recv s args fallback => exact .dot recv (e _ _ s) args fallback
  | _ => constructor <;> assumption

theorem Node.later {a b} (h : Node r t d x a b) (e : Embeds x y) : Node r t d y a b :=
  ⟨h.1.later e,h.2⟩

theorem node_at (r : lower.Region) (n : raw.Node) (room : Room r.nodes n) :
    ∃ j, lower.Region.node r n = .ok j ∧ Edge r.nodes n j :=
  ⟨_,by simp [lower.Region.node,lift],offset _ _ room⟩

theorem rows_at (r : lower.Region) (b : raw.Bundle) (room : Room r.bundles b) :
    ∃ j, lower.Region.rows r b = .ok j ∧ Edge r.bundles b j :=
  ⟨_,by simp [lower.Region.rows,lift],offset _ _ room⟩

theorem body_at (r : lower.Region) (b : raw.Body) (room : Room r.bodies b) :
    ∃ j, lower.Region.body r b = .ok j ∧ Edge r.bodies b j :=
  ⟨_,by simp [lower.Region.body,lift],offset _ _ room⟩

theorem term (words : Indexed x) (room : x.words.val.length < Usize.max)
    (valid : Fits r t d p) :
    ∃ y q, lower.Region.expression r p t d x = .ok (q,y) ∧ Indexed y ∧ Embeds x y ∧
      y.words.val.length ≤ x.words.val.length + 1 ∧ Image r t d y p q := by
  cases p <;> simp only [Fits] at valid
  case Number i =>
    obtain ⟨a,get,ok⟩ := valid
    obtain ⟨n,read,law⟩ := literal_record _ _ false _ get ok
    exact ⟨x,.Number n,by simp [lower.Region.expression,read],words,Embeds.refl _,by omega,
      .number get ok law⟩
  case Text u b =>
    obtain ⟨i,y,write,yes⟩ := part words room r valid
    exact ⟨y,.Text i b,by simp [lower.Region.expression,write],yes.index,yes.old,yes.size,
      .string yes.name⟩
  case Resolve u =>
    obtain ⟨i,y,write,yes⟩ := part words room r valid
    exact ⟨y,.Read i,by simp [lower.Region.expression,write],yes.index,yes.old,yes.size,
      .resolve yes.name⟩
  case Load =>
    let a := Array.to_slice (Array.make 4#usize [108#u8,111#u8,97#u8,100#u8])
    obtain ⟨i,y,write,yes⟩ := ascii words room a
    have exactUnits : a.val.map core.convert.num.FromU16U8.from =
        [108#u16,111#u16,97#u16,100#u16] := by
      simp only [a,Array.to_slice,Slice.from_val,Array.make_val]
      rfl
    rw [exactUnits] at yes
    refine ⟨y,.Read i,?_,yes.index,yes.old,yes.size,.load yes.name⟩
    unfold a at write
    simp [lower.Region.expression,lift,write]
  case Boolean => exact ⟨x,_,rfl,words,Embeds.refl _,by omega,.boolean⟩
  case Empty => exact ⟨x,_,rfl,words,Embeds.refl _,by omega,.empty⟩
  case Placeholder => exact ⟨x,_,rfl,words,Embeds.refl _,by omega,.placeholder⟩
  case Dot a s args b =>
    obtain ⟨left,here,right,every⟩ := valid
    obtain ⟨i,read,step⟩ := node_at _ _ left
    obtain ⟨j,fall,last⟩ := node_at _ _ right
    obtain ⟨n,y,write,yes⟩ := part words room r here
    cases args with
    | none =>
      exact ⟨y,.Dot i n (some ⟨r.unit,s⟩) none j,
        by simp [lower.Region.expression,read,fall,write,lower.Region.locate],
        yes.index,yes.old,yes.size,.dot step yes.name trivial last⟩
    | some ps =>
      obtain ⟨k,get,more'⟩ := rows_at _ _ (every ps rfl)
      exact ⟨y,.Dot i n (some ⟨r.unit,s⟩) (some k) j,
        by simp [lower.Region.expression,get,read,fall,write,lower.Region.locate],
        yes.index,yes.old,yes.size,.dot step yes.name more' last⟩
  case Call a b =>
    obtain ⟨i,read,step⟩ := node_at _ _ valid.1
    obtain ⟨j,get,next⟩ := rows_at _ _ valid.2
    exact ⟨x,.Call i j,by simp [lower.Region.expression,read,get],words,Embeds.refl _,
      by omega,.call step next⟩
  case Select a b =>
    obtain ⟨i,read,step⟩ := node_at _ _ valid.1
    obtain ⟨j,get,next⟩ := rows_at _ _ valid.2
    exact ⟨x,.Select i j,by simp [lower.Region.expression,read,get],words,Embeds.refl _,
      by omega,.project step next⟩
  case Binary op a b =>
    obtain ⟨i,read,step⟩ := node_at _ _ valid.1
    obtain ⟨j,get,next⟩ := node_at _ _ valid.2
    exact ⟨x,.Binary op i j,by simp [lower.Region.expression,read,get],words,Embeds.refl _,
      by omega,.binary step next⟩
  case Comparison a c =>
    obtain ⟨i,read,step⟩ := node_at _ _ valid.1
    exact ⟨x,.Comparison i (core.num.Usize.saturating_add r.chains c),
      by simp [lower.Region.expression,read,lift],words,Embeds.refl _,by omega,
      .chain step (offset _ _ valid.2)⟩
  case Block a =>
    obtain ⟨i,get,step⟩ := body_at _ _ valid
    exact ⟨x,.Block i,by simp [lower.Region.expression,get],words,Embeds.refl _,by omega,.block step⟩
  case Capture b =>
    obtain ⟨i,get,step⟩ := rows_at _ _ valid
    exact ⟨x,.Capture i,by simp [lower.Region.expression,get],words,Embeds.refl _,by omega,.capture step⟩
  case List b =>
    obtain ⟨i,get,step⟩ := rows_at _ _ valid
    exact ⟨x,.List i,by simp [lower.Region.expression,get],words,Embeds.refl _,by omega,.list step⟩
  case Grace a g =>
    obtain ⟨i,get,step⟩ := node_at _ _ valid
    exact ⟨x,.Grace i g.prefix g.suffix,by simp [lower.Region.expression,get],
      words,Embeds.refl _,by omega,.grace step⟩
  case Unary op a =>
    obtain ⟨i,get,step⟩ := node_at _ _ valid
    exact ⟨x,.Unary op i,by simp [lower.Region.expression,get],words,Embeds.refl _,by omega,.unary step⟩
  case Spread n s =>
    obtain ⟨i,get,step⟩ := node_at _ _ valid
    exact ⟨x,.Spread i (some ⟨r.unit,s⟩),by simp [lower.Region.expression,get,lower.Region.locate],
      words,Embeds.refl _,by omega,.spread step⟩

end RustM4.Lowering
