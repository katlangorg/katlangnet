import Proofs.Driver.NewFamily

/-! Total resolution after any parsed head, with and without a previous declaration. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {t u : raw.Tree} {p a : Point}

variable {ps : List Pat} {x : Pat}

variable {s : Source} {g : Group} {more : List Group} {idx : Usize} {ids : List raw.Group}
  {names : ByName} {word : Word} {m q : Parser} {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

variable {id loc : source.Span}

variable {slot first : Usize}
variable {st : HeadStart} {k : catalog.Key} {fact : signatures.Facts}
variable {old : Option Group} {bad fresh : Bool} {pending : Pending}

theorem findNew (h : AwaitClause w zone m items ids names st.slot (w.s.word st.first.val).span)
    (live : Live w (zone.activeMask ids) p m)
    (table : st.table = zone.table)
    (absent : familyFor w.s items (w.s.word st.first.val).span = none)
    (room : m.tree.groups.val.length < Usize.max) (more : ids.length < Usize.max) :
    ∃ q idx js after, Arrived w zone m p items st ids q idx js after := by
  let id := (w.s.word st.first.val).span
  let word := w.s.spelling id
  obtain ⟨tab,get,ord,ns,dir,len,loc⟩ := h.active
  have pos := entryAt dir loc
  have orderSpace : tab.order.val.length < Usize.max := by rw [ord];exact more
  have space : m.declarations.families.val.length < Usize.max := live.groups.trans_lt room
  have miss := h.aligned.absent absent
  let idx := Arena.fresh m.tree.groups
  let sym := slotFor (properties w.s items.declarations) names word
  let n := createGroup m st.public room space
  let q := {n with declarations := installGroup n zone.table st.slot tab sym orderSpace idx}
  have write := installation n zone.table st.slot tab sym orderSpace idx
  have big := createBase m st.public room space
  let js := ids ++ [idx]
  have fresh : ¬existsAt m.tree (.group idx) := by simp [existsAt,idx,Arena.index]
  have safe : Preserves (zone.activeMask ids) m.tree (zone.activeMask js) := by
    unfold js;rw [zone.join];exact Preserves.openNew fresh
  have other : idx ∉ ids := fun yes => fresh (live.ownedSlots _ (zone.inScope yes))
  have base : Base zone.parent q := write.base (h.toBase.trans big) (by rw [Zone.table,Arena.index])
  have now : Live w (zone.activeMask js) p q := by
    unfold js
    rw [zone.join]
    exact write.live (createLive live _ _ _)
  have keep : Holds m.tree (zone.activeMask ids) q.tree := supports big.toExtends _
  have lines := h.toLinesAt.weaken (u := q.tree) keep safe (fun _ x => x) (fun _ x => x) (fun _ x => x)
  have pend := h.pending.retain (q := q) keep safe (fun _ _ _ a => big.groups a)
    (fun _ _ _ a => big.families a)
  obtain ⟨t,tAt,order,reg⟩ := newEntry n get dir loc orderSpace idx
  refine ⟨q,idx,js,placed names word idx,Home.ofFresh base lines pend h.fresh h.aligned absent other ?_
    ⟨t,tAt,by rw [order,ord],ns,reg,len⟩,now,
    allocateFamily table get pos miss room space orderSpace,keep,safe,?_,?_⟩
  · unfold idx;rw [Arena.index]
    exact includedLength h.toBase.groups
  · rw [absent]
    exact createAssembly live st.public room space _
  exact (write.cost p).trans_le (createCost m p st.public room space).le

theorem findAny
    (h : ScannedHeader w zone m p items st ps k fact bad ids names)
    (budget : Allows w m p xs (unitsFor items+pieces ps+360)) :
    ∃ q idx js after, Arrived w zone m p items st ids q idx js after := by
  cases eq : familyFor w.s items (w.s.word st.first.val).span with
  | none =>
    have len := h.scope.aligned.paired.length_eq
    have := familyCount items.groups
    unfold Allows unitsFor bill at budget
    exact findNew h.scope h.toLive h.table eq (by omega) (by omega)
  | some g =>
    obtain ⟨idx,step,here,old⟩ := findPresent h.scope h.table eq
    exact ⟨m,idx,ids,names,here,h.toLive,step,Holds.now _ _,Preserves.refl _ _,
      by rw [eq];exact old,by omega⟩

end

/-! A change confined to the active family preserves its scope. -/

section

variable {w : SourceFile} {p : Point}

variable {x : Pat} {i j : Nat}

variable {idx : Usize} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm} {m y : Parser}
  {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {cs : raw.Clauses} {f : Family} {fresh : Bool}

/-- The active entry can be rewritten without disturbing the other groups,
including the proofs for ordinary groups in completed nested scopes. -/
def patchGroup (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) :=
  {m with
    tree := Fragment.setGroup m.tree idx cs
    declarations := Fragment.setFamily m.declarations idx f}

theorem patchBase (h : Base zone.parent m)
    (fresh : zone.parent.tree.groups.val.length ≤ idx.val) (cs : raw.Clauses) (f : Family) :
    Base zone.parent (patchGroup m idx cs f) := by
  refine ⟨{h.toExtends with groups := ?_},h.tables,?_⟩
  · intro j x hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    change (write m.tree.groups idx cs).val[j]? = some x
    rw [Arena.untouched _ _ _ _ (by omega)]
    exact h.groups hit
  intro j x hit
  have := (List.getElem?_eq_some_iff.mp hit).choose
  have same := zone.earlier
  change (write m.declarations.families idx f).val[j]? = some x
  rw [Arena.untouched _ _ _ _ (by omega)]
  exact h.families hit

theorem Home.patch (h : Home w zone m items ids names idx id) (cs : raw.Clauses) (f : Family) :
    Home w zone (patchGroup m idx cs f) items ids names idx id := by
  have keep := alteredGroup m.tree idx cs (zone.inScope h.own)
  have lines := h.toLinesAt.weaken keep (Preserves.refl _ _) (fun _ x => x) (fun _ x => x) (fun _ x => x)
  refine ⟨patchBase h.toBase (h.localIds _ h.own) _ _,lines,h.localIds,h.own,h.armLimit,h.active,?_⟩
  intro b same
  obtain ⟨aligned,beside,num⟩ := h.order b same
  refine ⟨aligned,beside.stable keep ?_ ?_,num⟩
  · intro i _ ne y get
    change (write m.tree.groups idx cs).val[i.val]? = some y
    rwa [Arena.untouched _ _ _ _ (mt UScalar.eq_of_val_eq ne)]
  intro i _ ne y get
  change (write m.declarations.families idx f).val[i.val]? = some y
  rwa [Arena.untouched _ _ _ _ (mt UScalar.eq_of_val_eq ne)]

theorem patchBill (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) (p : Point) :
    bill (patchGroup m idx cs f) p = bill m p := by
  simp [bill,patchGroup,Fragment.setGroup,Fragment.setFamily,write_val]

end

/-! Changes to an active family preserve every completed ordinary declaration. -/

section

variable {w : SourceFile} {r : Mask} {p : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {idx : Usize} {m q : Parser}

open Machine (Steps dispatch)

variable {loc : source.Span}

variable {first : Usize}
variable {k : catalog.Key} {fact : signatures.Facts}
variable {cs : raw.Clauses} {f : Family}

theorem patchLive {cs' : raw.Clauses} (h : Live w r p m)
    (open' : r (.group idx))
    (stored : m.tree.groups.val[idx.val]? = some cs')
    (conditional : cs.grouping = .Conditional) (f : Family) :
    Live w r p (patchGroup m idx cs f) := by
  have keep := alteredGroup m.tree idx cs open'
  refine ⟨h.toAt.transport keep (Preserves.refl _ _),h.numbers,h.holes,h.assignments,?_,?_,?_⟩
  · simp [patchGroup,Fragment.setGroup,Fragment.setFamily,write_val,h.groups]
  · intro i g get kind
    change (write m.tree.groups idx cs).val[i.val]? = some g at get
    have ne : i.val ≠ idx.val := by
      intro eq
      rw [eq,Arena.written stored] at get
      cases get
      rw [conditional] at kind;contradiction
    rw [Arena.untouched _ _ _ _ ne] at get
    obtain ⟨free,q,k,x,s,bs,loc,fact,first,saved⟩ := h.cert i g get kind
    refine ⟨free,q,k,x,s,bs,?_,fact,first,saved.after keep⟩
    change (write m.declarations.families idx f).val[i.val]? = some q
    rwa [Arena.untouched _ _ _ _ ne]
  intro k active
  have yes := h.ownedSlots k active
  cases k <;> first | exact yes | simpa [existsAt,patchGroup,Fragment.setGroup,write_val] using yes

end

end RustM3.Driver
