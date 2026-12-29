import Proofs.M4.MeterDown

/-! Normalize from the innermost receiver outwards. At every
iteration the replacement receiver fits under the same depth as
the one recorded by the first loop. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations RustM2

private theorem next_node {path : alloc.vec.Vec raw.Node} {i j : Usize}
    (positive : (i != 0#usize) = true)
    (step : lift (core.num.Usize.saturating_sub i 1#usize) = .ok j)
    (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice raw.Node)
      (alloc.vec.Vec.deref path) j = .ok (some n)) :
    i.val = j.val + 1 ∧ (path.val.take i.val).reverse = n :: (path.val.take j.val).reverse := by
  cases Result.ok_injective step
  have move : i.val = (core.num.Usize.saturating_sub i 1#usize).val + 1 := by
    have nonzero : i.val ≠ 0 := by simpa using positive
    simp [RustM3.sub_val];omega
  simp only [readAt,deref_val,Result.ok.injEq] at get
  have low := (List.getElem?_eq_some_iff.mp get).choose
  have item := (List.getElem?_eq_some_iff.mp get).choose_spec
  refine ⟨move,?_⟩
  rw [move,List.take_succ_eq_append_getElem low,List.reverse_append,item]
  rfl

private theorem update {f pos d} (call : raw.Tree.emit a f pos d = .ok (n,b)) :
    Blocks.Growth a b ∧ b.nodes.val[n.val]? = some ⟨f,pos,pos,d⟩ ∧ b.bundles = a.bundles := by
  rw [raw.Tree.emit] at call
  obtain ⟨step,get⟩ := Blocks.push call
  refine ⟨step.toGrowth,get,?_⟩
  rw [raw.Tree.push_expr] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private abbrev Built (p : Parser) (path : alloc.vec.Vec raw.Node) (n : raw.Node) (i : Usize)
    (m : Result (raw.Node × Parser)) :=
  Returns (fun out => ∀ k, Ramp p.tree (path.val.take i.val).reverse k → Under p.tree n k →
    Spent p.tree out.2.tree i.val ∧ out.2.stack = p.stack ∧
      out.2.tree.bundles = p.tree.bundles) m

private theorem rebuild (path) : ∀ (p : Parser) n i,
    Built p path n i (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Built p path n i (loop p n i))
  · frame_admissible
  intro loop ih p n i out run k ramp under
  dsimp only at run
  split at run
  case isFalse h =>
    cases Result.ok_injective run
    have zero : i = 0#usize := UScalar.eq_of_val_eq (by simpa using h)
    subst i
    exact ⟨.refl _,rfl,rfl⟩
  rename_i positive
  obtain ⟨j,dec,run⟩ := returned run
  obtain ⟨o,item,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨num,head⟩ := next_node positive dec item
  rw [head] at ramp
  obtain ⟨e,get,run⟩ := returned run
  obtain ⟨d,more,low,cap,high⟩ := finish ramp get
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨⟨_,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,t⟩,make,run⟩ := returned run
    obtain ⟨tree,stack,_⟩ := ungrace strip
    rw [tree] at make
    obtain ⟨child,hit,size⟩ := under
    have step := emit make (fun _ => ⟨cap,child,hit,size.trans_lt low⟩)
    obtain ⟨move,add,bundles⟩ := update make
    obtain ⟨next,last,rows⟩ := ih {v with tree := t} target j out run d (more.grow move)
      ⟨_,add,high⟩
    exact ⟨(step.trans next).raise (by omega),last.trans stack,rows.trans bundles⟩
  all_goals simp at run

theorem normalize {m} (run : opens.Parser.normalize_open p n = .ok (m,q)) (ok : Ranked p.tree) :
    Spent p.tree q.tree 256 ∧ q.stack = p.stack ∧ q.tree.bundles = p.tree.bundles := by
  rw [opens.Parser.normalize_open] at run
  obtain ⟨⟨r,t,v,d,s,o,path,root⟩,walk,run⟩ := returned run
  obtain ⟨⟨mid,u⟩,strip,rest⟩ := returned run
  obtain ⟨tree,stack,k,ramp,high⟩ := down walk ok
  change t = p.tree at tree
  change s = p.stack at stack
  change Ramp p.tree path.val.reverse k at ramp
  subst t s
  obtain ⟨same,prior,target⟩ := ungrace strip
  change u.tree = p.tree at same
  have move := rebuild path u mid _ (m,q) rest k
  change Ramp u.tree (path.val.take path.val.length).reverse k → _ at move
  rw [List.take_length,same] at move
  obtain ⟨used,last,rows⟩ := move ramp (target k ok high)
  have size := ramp.price
  rw [List.length_reverse] at size
  exact ⟨used.raise size,last.trans prior,rows⟩

end RustM4.ParserRoom.Meter
