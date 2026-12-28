import Relations.M4.CoreBridge
import Proofs.M4.CoreHeads
import Proofs.M4.Family

/-! The property proved by structural induction. A query may refer
to a shared subtree. Universally quantifying over the linked address
avoids an assumption about the number or order of uses. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel RustM3 Lowering

def Translated (r : lower.Region) (t : Slice U16) (d : raw.Document) (g : graph.Graph) :
    Storage.Query → Storage.Data → Prop
  | .node i,_ => FreeNode r d.tree i → ∀ j, Edge r.nodes i j → ∃ e, View g (.node j) (.term e)
  | .form f,_ => FreeForm r d.tree f → FreeChildren r d.tree f →
      ∀ q, Image r t d g.names f q → ∃ e, View g (.term q) (.term e)
  | .bundle i,_ => FreeRows r d.tree i → ∀ j, Edge r.bundles i j → ∃ es, View g (.bundle j) (.rows es)
  | .nodes xs,_ => (∀ n ∈ xs, FreeNode r d.tree n) →
      ∀ ys, List.Forall₂ (Edge r.nodes) xs ys → ∃ es, View g (.rows ys) (.rows es)
  | .optional b,_ => FreeArgs r d.tree b →
      ∀ c, Optional r.bundles b c → ∃ es, View g (.option c) (.option es)
  | .chain i,_ => ∀ j, Edge r.chains i j → ∃ ls, View g (.chain j) (.links ls)
  | .links xs,_ => (∀ l ∈ xs, FreeNode r d.tree l.operand) →
      ∀ ys, List.Forall₂ (Link r) xs ys → ∃ es, View g (.links ys) (.links es)
  | .body i,_ => FreeBody r d.tree i → ∀ j, Edge r.bodies i j → ∃ a, View g (.body j) (.body a)
  | .declarations ds,_ => (∀ p ∈ ds, FreeMember r d.tree p) → ∀ owner ms, Declarations r t d.tree g owner ds ms →
      ∃ xs, View g (.members ms) (.members xs)
  | .declaration p,_ => FreeMember r d.tree p → ∀ owner m, Direct r t d.tree g owner p m → ∃ x, View g (.member m) (.member x)
  | .branches cs,.branches arms => (∀ c ∈ cs, FreeBody r d.tree c.body) →
      ∀ ds, List.Forall₂ (WrittenArm r) cs ds →
      ∃ bs, View g (.arms ds) (.arms bs) ∧ List.Forall₂ (Branch r t d g) arms bs
  | .clause c,.arm a => FreeBody r d.tree c.body → ∀ x, WrittenArm r c x →
      ∃ b, View g (.arm x) (.arm b) ∧ Branch r t d g a b
  | _,_ => True

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g : graph.Graph}

theorem sourceWord {n : graph.Name} {s : source.Span} (domain : Heads.exactString t s)
    (read : Words.Spells g.names n (Words.SourceWord t s)) : ∃ x, Heads.readsText g n x := by
  obtain ⟨_,x,eq⟩ := domain
  exact ⟨x,by simpa only [Heads.readsText,Words.SourceWord,eq] using read⟩

theorem clauseName {c cs h body rest}
    (read : Storage.Reads d.tree (.branches (c::cs)) (.branches (.mk h body::rest))) :
    h.nameSpan = c.name := by
  cases read with
  | branches_cons first _ =>
    cases first
    rfl

theorem writtenTarget {cs xs} (matched : List.Forall₂ (WrittenArm r) cs xs)
    {x} (mem : x ∈ xs) : x.body.val ∈ targets r cs := by
  induction matched with
  | nil => cases mem
  | cons p _ ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      exact List.mem_cons.mpr (.inl p.1)
    exact List.mem_cons_of_mem _ (ih tail)

theorem layout {c : raw.Clauses} {head tail id a}
    (front : c.branches.val = head::tail) (arms : Arms r c id a) (marks : Marked r g c) :
    GroupLayout g id a := by
  obtain ⟨paired,shape⟩ := arms
  cases h : c.grouping with
  | Ordinary =>
    left
    simpa only [h] using shape
  | Conditional =>
    simp only [h] at shape
    right
    refine ⟨shape.1,shape.2.1,?_,fun x mem =>
      ⟨shape.2.2 x mem,marks h x.body.val (writtenTarget paired mem)⟩⟩
    intro absent
    have length := paired.length_eq
    simp [front,absent] at length

theorem group (slots : SeparateUses r d.tree d.root) {i tag a rest} (source : Storage.Reads d.tree (.declaration (.Clauses i))
    (.declaration (.clauses tag a rest)))
    (domain : Domain t d (.declaration (.clauses tag a rest)))
    (children : ∀ (c : raw.Clauses), d.tree.groups.val[i.val]? = some c →
      Domain t d (.branches (a::rest)) →
        Translated r t d g (.branches c.branches.val) (.branches (a::rest))) :
    Translated r t d g (.declaration (.Clauses i)) (.declaration (.clauses tag a rest)) := by
  intro _ owner m entered
  cases source with
  | @group _ clauses _ _ get branches =>
    cases domain with
    | @family _ head body _ spelling bodies =>
      cases entered with
      | @group _ _ group first xs _ _ _ stored front member word read arms marks =>
        cases Option.some.inj (stored.symm.trans get)
        have view := children _ get bodies (slots.arms _ (List.mem_of_getElem? get))
        rw [front] at branches
        rw [clauseName (d := d) branches] at spelling
        obtain ⟨s,text⟩ := sourceWord (g := g) spelling word
        obtain ⟨bs,sees,_⟩ := view _ arms.1
        exact ⟨_,.family member text read (layout front arms marks) sees⟩

theorem recoverArms {cs xs ds}
    (read : Storage.Reads d.tree (.branches cs) (.branches xs))
    (stored : List.Forall₂ (WrittenArm r) cs ds)
    (views : ∀ (c : raw.Clause) a, Storage.Reads d.tree (.clause c) (.arm a) →
      Domain t d (.arm a) → Translated r t d g (.clause c) (.arm a))
    (domain : Domain t d (.branches xs)) (used : ∀ c ∈ cs, FreeBody r d.tree c.body) :
    ∃ bs, View g (.arms ds) (.arms bs) ∧ List.Forall₂ (Branch r t d g) xs bs := by
  induction stored generalizing xs with
  | nil =>
    cases read
    exact ⟨[],.arms_nil,.nil⟩
  | cons first _ ih =>
    cases read with
    | branches_cons one tail =>
      cases domain with
      | arms_cons ok rest =>
        obtain ⟨b,view,link⟩ := views _ _ one ok (used _ List.mem_cons_self) _ first
        obtain ⟨bs,more,links⟩ := ih tail rest (fun c h => used c (List.mem_cons_of_mem _ h))
        exact ⟨b::bs,.arms_cons view more,.cons link links⟩

end RustM4.CoreView
