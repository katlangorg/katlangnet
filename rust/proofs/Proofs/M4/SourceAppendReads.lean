import Proofs.M4.AbsentChains
import Proofs.M4.ExtentComplete

/-! Before the declaration pass, the imported rows, chains, bodies and
expressions occupy separate sections after the corresponding old tables.
Use the physical position of each entry to choose its read bounds. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Configured.Absent Lowering

namespace SourceAppendReads

variable {g a : graph.Graph} {r : lower.Region} {t : Slice U16} {d : raw.Document}

private theorem entry {α β : Type} {src : List α} {old out : List β} {base : Usize}
    {rel : α → β → Prop} {x : β} (data : Section base src out rel)
    (count : out.length = old.length + src.length)
    (kept : ∀ i, i < old.length → out[i]? = old[i]?) (offset : base.val = old.length)
    (mem : x ∈ out) : x ∈ old ∨ ∃ e ∈ src, rel e x := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  by_cases prior : i < old.length
  · rw [kept i prior] at get
    exact .inl (List.mem_of_getElem? get)
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  have inside : i - old.length < src.length := by omega
  obtain ⟨_,atId,rep⟩ := data _ _ (List.getElem?_eq_getElem inside)
  rw [offset,Nat.add_sub_of_le (Nat.le_of_not_gt prior)] at atId
  cases Option.some.inj (atId.symm.trans get)
  exact .inr ⟨_,List.getElem_mem inside,rep⟩

-- A dot can add two positions to a bundle. Comparisons add one to a
-- chain. The correspondence preserves the full list, including repeats.
private theorem width {α β : Type} {xs : List (RustM2.Vec α)} {ys : List (RustM2.Vec β)}
    {rel : α → β → Prop} {base i j : Usize} {k : Nat}
    (data : Section base xs ys (fun u v => List.Forall₂ rel u.val v.val))
    (room : ∀ v ∈ xs, v.val.length + k ≤ Usize.max)
    (edge : Edge base i j) (inside : i.val < xs.length) :
    ∃ v, ys[j.val]? = some v ∧ v.val.length + k ≤ Usize.max := by
  obtain ⟨v,read,pairs⟩ := data _ _ (List.getElem?_eq_getElem inside)
  refine ⟨v,by rwa [edge],?_⟩
  rw [←pairs.length_eq]
  exact room _ (List.getElem_mem inside)

private theorem imported {f : raw.Form} {e : graph.Expression}
    (data : Rebased r t d a) (valid : Indices d.tree) (idx : Indexed d.tree f)
    (image : Image r t d a.names f e.term) : Term a e := by
  obtain ⟨z,site,extent⟩ := e
  change Image r t d a.names f z at image
  have platform := RustM3.Driver.platform
  cases image with
  | capture edge | list edge =>
    obtain ⟨_,get,_⟩ := width data.rows valid.width edge idx
    simp [Term,Ownership.children,get]
  | project _ edge =>
    obtain ⟨_,get,space⟩ := width data.rows valid.width edge idx
    simp [Term,Ownership.children,get]
    omega
  | call head edge =>
    obtain ⟨_,get,space⟩ := width data.rows valid.width edge idx.2
    obtain ⟨_,callee,_⟩ := data.nodes _ _ (List.getElem?_eq_getElem idx.1)
    rw [←head] at callee
    have low := (List.getElem?_eq_some_iff.mp callee).choose
    simp [Term,Ownership.children,Ownership.arguments,get,low]
    omega
  | chain _ edge =>
    obtain ⟨_,get,space⟩ := width data.links valid.chain edge idx
    simp [Term,Ownership.children,get]
    omega
  | @dot _ _ args _ _ _ target _ _ _ route _ =>
    cases args <;> cases target <;> simp only [Optional] at route
    · simp [Term,Ownership.children]
      omega
    obtain ⟨_,get,space⟩ := width data.rows valid.width route idx
    simp [Term,Ownership.children,Ownership.arguments,get]
    omega
  | _ =>
    refine ⟨⟨_,rfl,?_⟩,by simp⟩
    simp only [List.length_nil,List.length_cons]
    omega

private theorem earlier {e : graph.Expression} (ok : Term g e)
    (nodes : g.nodes.val.length ≤ a.nodes.val.length)
    (rows : Keeps g.rows.val a.rows.val) (links : Keeps g.links.val a.links.val) : Term a e := by
  obtain ⟨⟨es,read,space⟩,callee⟩ := ok
  refine ⟨⟨es,?_,space⟩,fun f r eq => (callee f r eq).trans_le nodes⟩
  generalize e.term = z at read ⊢
  cases z
  case Capture | List | Call | Select =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ get,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ get,rfl⟩
  case Comparison =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,links _ _ get,rfl⟩
  all_goals exact read

end SourceAppendReads

open SourceAppendReads

theorem source_append_reads {unit : graph.Unit} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {g h : graph.Graph}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (old : Safe g)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) : Safe h := by
  have valid := ParserRoom.Extent.indices read
  obtain ⟨nodes,_,xs,links,_⟩ := appended_arrays index fit.tables call
  obtain ⟨a,keep,data,_,_,_,count,_,_,slots,_,stay,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have later := Growth.owners rest (by simp [enumerated]) pass
  apply later.holds
  have rows : g.rows.val.length ≤ a.rows.val.length := by rw [sizes.rows]; omega
  refine ⟨old.blank.trans_le rows,?_,?_⟩
  · intro alg mem
    have fields : Section (baseOf unit g).bodies d.tree.bodies.val a.bodies.val
        (Fields (baseOf unit g)) := by
      intro i s hit
      obtain ⟨_,get,shell⟩ := slots i s hit
      exact ⟨_,get,shell.1⟩
    rcases entry fields count stay rfl mem with prior | ⟨s,hit,_,left,right⟩
    · have route := old.rows alg prior
      exact ⟨route.1.trans_le rows,route.2.trans_le rows⟩
    obtain ⟨first,last⟩ := valid.rows s hit
    unfold Route
    rw [left,right,sizes.rows]
    exact ⟨Nat.add_lt_add_left first _,Nat.add_lt_add_left last _⟩
  intro e mem
  -- The full append and its final pass agree on the old prefix.
  have more : g.nodes.val.length ≤ a.nodes.val.length := by rw [sizes.nodes]; omega
  have same (i : Nat) (low : i < g.nodes.val.length) :
      a.nodes.val[i]? = g.nodes.val[i]? := by
    have mid := low.trans_le more
    rw [List.getElem?_eq_getElem mid,List.getElem?_eq_getElem low]
    exact (later.adds.preserved _ _ (List.getElem?_eq_getElem mid)).symm.trans
      (nodes _ _ (List.getElem?_eq_getElem low))
  rcases entry data.nodes sizes.nodes same rfl mem with prior | ⟨x,hit,rep⟩
  · rw [later.links] at links
    exact earlier (old.terms e prior) more keep.rows (Keeps.append xs links)
  exact imported data valid (valid.terms x hit) rep.1

end RustM4.SourceAdmission
