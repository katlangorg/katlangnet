import Proofs.M4.NativeSeries

/-! Mathematics inserts each body once, then exposes it at two levels.
Read back both property lists in their own insertion order. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering

abbrev Pair := graph.Member × graph.Member × graph.Instance
abbrev FunctionNames := String × String × List String

structure Both (g h : graph.Graph) (owner root : graph.Instance) (ms ns : List graph.Member) :
    Prop where
  words : Words.Embeds g.names h.names
  members : Keeps g.members.val h.members.val
  length : g.bodies.val.length ≤ h.bodies.val.length
  own : ∀ props, Native g owner .Namespace [] props →
    Native h owner .Namespace [] (props ++ ms)
  math : ∀ props, Native g root .Namespace [] props →
    Native h root .Namespace [] (props ++ ns)
  other : ∀ i kind args props, i ≠ owner → i ≠ root → Native g i kind args props →
    Native h i kind args props

variable {g h t : graph.Graph} {i owner root : graph.Instance} {ms ns xs ys : List graph.Member}

theorem Both.step (distinct : owner ≠ root) (first : AddedTo g h root ns)
    (last : AddedTo h t owner ms) : Both g t owner root ms ns :=
  ⟨first.words.trans last.words,first.members.trans last.members,first.length.trans last.length,
    fun _ x => last.own _ (first.other _ _ _ _ distinct x),
    fun _ x => last.other _ _ _ _ (Ne.symm distinct) (first.own _ x),
    fun _ _ _ _ top inner x => last.other _ _ _ _ top (first.other _ _ _ _ inner x)⟩

theorem Both.trans (a : Both g h owner root ms ns) (b : Both h t owner root xs ys) :
    Both g t owner root (ms ++ xs) (ns ++ ys) :=
  ⟨a.words.trans b.words,a.members.trans b.members,a.length.trans b.length,
    fun _ x => by rw [←List.append_assoc]; exact b.own _ (a.own _ x),
    fun _ x => by rw [←List.append_assoc]; exact b.math _ (a.math _ x),
    fun _ _ _ _ ne alt x => b.other _ _ _ _ ne alt (a.other _ _ _ _ ne alt x)⟩

theorem Both.keeps (s : Both g h owner root ms ns) {w m body}
    (d : SourceImage.Declares g i w m body) : SourceImage.Declares h i w m body := by
  obtain ⟨key,read,atM⟩ := d
  exact ⟨key,s.words _ _ read,s.members _ _ atM⟩

theorem Both.still (s : Both g h owner root ms ns) {x ids}
    (fact : Offers g i x ids) (ne : ids.2 ≠ owner) (alt : ids.2 ≠ root) : Offers h i x ids :=
  ⟨s.keeps fact.1,s.other _ _ _ _ ne alt fact.2⟩

def Twin (g : graph.Graph) (owner root : graph.Instance) (f : FunctionNames) (p : Pair) : Prop :=
  Offers g root (plain f.1 f.2.2 .Math) (p.1,p.2.2) ∧
    SourceImage.Declares g owner (RustM2.Encoding.units f.2.1) p.2.1 p.2.2

structure Pairs (g h : graph.Graph) (owner root : graph.Instance) (es : List FunctionNames)
    (ids : List Pair) : Prop where
  delta : Both g h owner root (ids.map (·.2.1)) (ids.map Prod.fst)
  present : List.Forall₂ (Twin h owner root) es ids
  distinct : Fresh g h (ids.map (·.2.2))

theorem Pairs.empty {n} (g : graph.Graph) (owner root : graph.Instance)
    (ready : Lowering.Prepared g n) (diff : owner ≠ root) : Pairs g g owner root [] [] :=
  ⟨Both.step diff (AddedTo.initial (Ready.initial ready) root)
    (AddedTo.initial (Ready.initial ready) owner),.nil,⟨by simp,by simp⟩⟩

theorem Pairs.cons {m l e es ids} (pos : i.val = g.bodies.val.length)
    (top : owner.val < g.bodies.val.length) (inner : root.val < g.bodies.val.length)
    (step : Both g h owner root [l] [m]) (offered : Twin h owner root e (m,l,i))
    (rest : Pairs h t owner root es ids) :
    Pairs g t owner root (e::es) ((m,l,i)::ids) := by
  have ne : i ≠ owner := by intro eq;subst i;omega
  have alt : i ≠ root := by intro eq;subst i;omega
  exact ⟨step.trans rest.delta,
    .cons ⟨rest.delta.still offered.1 ne alt,rest.delta.keeps offered.2⟩ rest.present,
    rest.distinct.cons pos (visible offered.1) rest.delta.length⟩

end RustM4.SourceImage.Allocation
