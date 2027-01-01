import Proofs.M4.SourceLocatingStock
import Proofs.M4.SourceScheduledResolutionAsideReached
import Proofs.M4.SourceStoredFallback
import Proofs.M4.AbsentInstall

/-! The parser sets the name after a dot aside, also below a Grace. So the
operand of a Grace that a body opens never stands aside for a dot. Lowering,
splices and the native definitions keep this. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Lowering

/-- A Grace in an open row marks a stored name that does not stand aside. -/
def Clear (g : graph.Graph) (F : Nat → Prop) (n : graph.Node) : Prop :=
  n.val < g.nodes.val.length ∧ ∀ e o l r, g.nodes.val[n.val]? = some e →
    e.term = .Grace o l r → o.val < g.nodes.val.length ∧ ¬F o.val

/-- Every entry of the open row `k` is clear. -/
def Opening (g : graph.Graph) (F : Nat → Prop) (k : graph.Rows) : Prop :=
  ∃ v, g.rows.val[k.val]? = some v ∧ ∀ n ∈ v.val, Clear g F n

/-- `F` holds the expressions that stand aside for a dot. No body opens a Grace over one. -/
structure Aloof (g : graph.Graph) (F : Nat → Prop) : Prop where
  low : ∀ k, F k → k < g.nodes.val.length
  dots : ∀ e ∈ g.nodes.val, ∀ m k s x f, e.term = .Dot m k s x f → F f.val
  graces : ∀ k e o l r, F k → g.nodes.val[k]? = some e → e.term = .Grace o l r → F o.val
  blank : ∃ v, g.rows.val[0]? = some v ∧ v.val = []
  opens : ∀ b ∈ g.bodies.val, Opening g F b.opens

variable {g h v : graph.Graph} {F : Nat → Prop} {n : graph.Node}

private theorem Clear.later (ok : Clear g F n) (keep : Keeps g.nodes.val h.nodes.val) :
    Clear h F n := by
  obtain ⟨low,each⟩ := ok
  have le : g.nodes.val.length ≤ h.nodes.val.length := by
    by_contra less
    have low : h.nodes.val.length < g.nodes.val.length := by omega
    have := (List.getElem?_eq_some_iff.mp (keep _ _ (List.getElem?_eq_getElem low))).choose
    omega
  refine ⟨low.trans_le le,fun e o l r read form => ?_⟩
  have old := List.getElem?_eq_getElem low
  cases Option.some.inj ((keep _ _ old).symm.trans read)
  obtain ⟨inside,free⟩ := each _ o l r old form
  exact ⟨inside.trans_le le,free⟩

private theorem Opening.later {k} (ok : Opening g F k) (nodes : Keeps g.nodes.val h.nodes.val)
    (rows : Keeps g.rows.val h.rows.val) : Opening h F k := by
  obtain ⟨v,read,all⟩ := ok
  exact ⟨v,rows _ _ read,fun n mem => (all n mem).later nodes⟩

/-- Helper bodies add reads, blocks and calls, and each of them opens an old row. -/
theorem Aloof.adds (ok : Aloof g F) (more : Absent.Additions g h)
    (opens : ∀ b ∈ h.bodies.val, Opening g F b.opens) : Aloof h F := by
  refine ⟨fun k aside => (ok.low k aside).trans_le more.nodes,fun e mem m k s x f form => ?_,
    fun k e o l r aside read form => ?_,?_,fun b mem =>
      (opens b mem).later more.preserved more.original⟩
  · rcases more.terms e mem with old | new
    · exact ok.dots e old m k s x f form
    rw [form] at new
    cases new
  · have old := List.getElem?_eq_getElem (ok.low k aside)
    cases Option.some.inj ((more.preserved _ _ old).symm.trans read)
    exact ok.graces k _ o l r aside old form
  obtain ⟨v,read,nil⟩ := ok.blank
  exact ⟨v,more.original _ _ read,nil⟩

/-- Words, flags and a redirected address change no dot and no Grace. -/
theorem Aloof.same (ok : Aloof g F) (nodes : h.nodes = g.nodes) (rows : h.rows = g.rows)
    (opens : ∀ b ∈ h.bodies.val, ∃ a ∈ g.bodies.val, b.opens = a.opens) : Aloof h F := by
  refine ⟨by rw [nodes]; exact ok.low,by rw [nodes]; exact ok.dots,by rw [nodes]; exact ok.graces,
    by rw [rows]; exact ok.blank,fun b mem => ?_⟩
  obtain ⟨a,old,same⟩ := opens b mem
  rw [same]
  exact (ok.opens a old).later (by rw [nodes]; exact .refl _) (by rw [rows]; exact .refl _)

/-- A splice puts a block in the place of a call. -/
theorem Aloof.redirect (ok : Aloof g F) {node : graph.Node} {e : graph.Expression} {id}
    {nodes : alloc.vec.Vec graph.Expression}
    (set : nodes.val = g.nodes.val.set node.val {e with term := .Block id}) :
    Aloof {g with nodes} F := by
  have size : nodes.val.length = g.nodes.val.length := by rw [set,List.length_set]
  have back : ∀ (k : Nat) (x : graph.Expression), nodes.val[k]? = some x →
      (∀ i, x.term ≠ .Block i) → g.nodes.val[k]? = some x := by
    intro k x read plain
    by_cases same : node.val = k
    · subst same
      rw [set] at read
      have low := (List.getElem?_eq_some_iff.mp read).choose
      rw [List.getElem?_set_self (by simpa using low)] at read
      cases Option.some.inj read
      exact (plain id rfl).elim
    rwa [set,List.getElem?_set_ne same] at read
  refine ⟨fun k aside => by rw [size]; exact ok.low k aside,fun x mem m k s y f form => ?_,
    fun k x o l r aside read form => ?_,ok.blank,fun b mem => ?_⟩
  · obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    exact ok.dots x (List.mem_of_getElem? (back i x read (by rw [form]; exact nofun))) m k s y f
      form
  · exact ok.graces k x o l r aside (back k x read (by rw [form]; exact nofun)) form
  obtain ⟨v,read,all⟩ := ok.opens b mem
  refine ⟨v,read,fun n hit => ?_⟩
  obtain ⟨low,each⟩ := all n hit
  refine ⟨by rw [size]; exact low,fun x o l r at_ form => ?_⟩
  rw [size]
  exact each x o l r (back _ x at_ (by rw [form]; exact nofun)) form

open SourceScheduledResolution.Aside (Safe)

/-- A new document brings its own set of names that stand aside. -/
theorem Aloof.append {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {cap : Usize}
    {profile : reader.Profile} {region} {S : graph.Rows → Prop} (ok : Aloof g F)
    (prior : Stock.Kept S g) (read : parser.parse t cap profile = .ok d)
    (fit : Lowering.Budget unit g t d) (nodes : Keeps g.nodes.val h.nodes.val)
    (call : lower.append unit t d g = .ok (region,h)) : ∃ F, Aloof h F := by
  obtain ⟨R,safe⟩ := SourceScheduledResolution.Aside.parsed read
  have valid := ParserRoom.Extent.indices read
  obtain ⟨a,old,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ :=
    initial_keep prior.words fit.tables fit.slots
  have goes := call
  rw [run] at goes
  obtain ⟨_,pass,done⟩ := returned goes
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Absent.Growth.owners tail (by simp [enumerated]) pass).adds
  have rows := old.rows.trans adds.original
  let n := g.nodes.val.length
  let F' : Nat → Prop := fun k => F k ∨ ∃ j, k = n + j ∧ R j
  -- Each expression of the document has its copy after the old ones.
  have copy : ∀ (j : Nat) x, d.tree.nodes.val[j]? = some x → ∃ y, h.nodes.val[n + j]? = some y ∧
      Image (baseOf unit g) t d a.names x.form y.term := by
    intro j x hit
    obtain ⟨y,at_,image,_⟩ := data.nodes j x hit
    exact ⟨y,adds.preserved _ _ at_,image⟩
  have least : ∀ k, F k → k < n := ok.low
  have apart : ∀ j, ¬R j → ¬F' (n + j) := by
    rintro j free (old | ⟨i,same,aside⟩)
    · have := least _ old
      omega
    obtain rfl : j = i := by omega
    exact free aside
  have stay : ∀ k, Opening g F k → Opening h F' k := by
    rintro k ⟨v,at_,all⟩
    refine ⟨v,rows _ _ at_,fun m mem => ?_⟩
    obtain ⟨low,each⟩ := all m mem
    have here := nodes _ _ (List.getElem?_eq_getElem low)
    refine ⟨(List.getElem?_eq_some_iff.mp here).choose,fun e o l r found form => ?_⟩
    cases Option.some.inj (here.symm.trans found)
    obtain ⟨inside,free⟩ := each _ o l r (List.getElem?_eq_getElem low) form
    have there := nodes _ _ (List.getElem?_eq_getElem inside)
    refine ⟨(List.getElem?_eq_some_iff.mp there).choose,?_⟩
    rintro (old | ⟨j,same,_⟩)
    · exact free old
    have : o.val < n := inside
    omega
  have shut : Opening h F' 0#usize := by
    obtain ⟨v,at_,nil⟩ := ok.blank
    exact ⟨v,rows _ _ at_,by simp [nil]⟩
  have scopes : ∀ s ∈ d.tree.bodies.val, ∀ k, Edge (baseOf unit g).bundles s.opens k →
      Opening h F' k := by
    intro s mem k edge
    have source := List.getElem?_eq_getElem (valid.rows s mem).1
    obtain ⟨v,at_,pairs⟩ := data.rows _ _ source
    rw [← show k.val = _ from edge] at at_
    refine ⟨v,adds.original _ _ at_,SourceImage.across pairs fun x hit y spot => ?_⟩
    obtain ⟨low,free⟩ := safe.rows _ (List.mem_of_getElem? source) x hit
    have spot : y.val = n + x.val := spot
    obtain ⟨z,found,image⟩ := copy _ _ (List.getElem?_eq_getElem low)
    rw [← spot] at found
    refine ⟨(List.getElem?_eq_some_iff.mp found).choose,fun e o l r here form => ?_⟩
    cases Option.some.inj (found.symm.trans here)
    have below := safe.nodes _ _ (List.getElem?_eq_getElem low) free
    generalize raw : (d.tree.nodes.val[x.val]).form = w at image below
    rw [form] at image
    cases image with
    | @grace j _ _ next =>
      obtain ⟨inside,free⟩ : SourceScheduledResolution.Aside.Inside R d.tree j := below
      have next : o.val = n + j.val := next
      obtain ⟨_,there,_⟩ := copy _ _ (List.getElem?_eq_getElem inside)
      rw [next]
      exact ⟨(List.getElem?_eq_some_iff.mp there).choose,apart _ free⟩
  have final := Stock.lowered (S := Opening h F') read
    ⟨prior.words,prior.named,prior.blank,prior.idle,shut,fun b mem => stay _ (ok.opens b mem)⟩
    fit scopes call
  refine ⟨F',?_,?_,?_,?_,final.opened⟩
  · rintro k (old | ⟨j,rfl,aside⟩)
    · exact (List.getElem?_eq_some_iff.mp
        (nodes _ _ (List.getElem?_eq_getElem (least k old)))).choose
    obtain ⟨_,hit,_⟩ := safe.apart j aside
    obtain ⟨_,there,_⟩ := copy _ _ hit
    exact (List.getElem?_eq_some_iff.mp there).choose
  · intro e mem m k s x f form
    rcases adds.terms e mem with old | new
    · obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp old
      have here := adds.preserved _ _ at_
      by_cases low : i < n
      · cases Option.some.inj ((nodes _ _ (List.getElem?_eq_getElem low)).symm.trans here)
        exact .inl (ok.dots _ (List.getElem_mem low) m k s x f form)
      have high := (List.getElem?_eq_some_iff.mp at_).choose
      rw [sizes.nodes] at high
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      have inside : j < d.tree.nodes.val.length := by
        change n + j < n + _ at high
        omega
      obtain ⟨y,found,image⟩ := copy j _ (List.getElem?_eq_getElem inside)
      cases Option.some.inj (found.symm.trans here)
      generalize raw : (d.tree.nodes.val[j]).form = w at image
      rw [form] at image
      cases image with
      | dot _ _ _ back =>
        exact .inr ⟨_,back,(safe.dot (List.getElem?_eq_getElem inside) raw).2⟩
    rw [form] at new
    cases new
  · rintro k e o l r (old | ⟨j,rfl,aside⟩) found form
    · have here := List.getElem?_eq_getElem (least k old)
      cases Option.some.inj ((nodes _ _ here).symm.trans found)
      exact .inl (ok.graces k _ o l r old here form)
    obtain ⟨x,hit,shape⟩ := safe.apart j aside
    obtain ⟨y,there,image⟩ := copy _ _ hit
    cases Option.some.inj (there.symm.trans found)
    rw [form] at image
    rcases shape with ⟨_,raw⟩ | ⟨i,_,_,_,raw,low,_⟩ <;> rw [raw] at image
    · cases image
    cases image with
    | grace next => exact .inr ⟨_,next,low⟩
  obtain ⟨v,at_,nil⟩ := ok.blank
  exact ⟨v,rows _ _ at_,nil⟩

end RustM4.Configured.SourceLocating
