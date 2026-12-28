import Proofs.M4.RebasedRows
import Proofs.M4.HeadLists
import Relations.M4.Document

/-! Composition for the actual imported arena. The remainder on the
right consists of the two declaration passes of the same call. It does
not receive the old arena or a separately reconstructed table. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2 Words

abbrev bodiesAt (r : lower.Region) (it : Iter raw.Scope) (g : graph.Graph) :=
  lower.append_loop4 it g r.unit r.nodes r.bodies r.bundles r.patterns r.chains

abbrev declareAt (r : lower.Region) (t : Slice U16) (tree : raw.Tree)
    (it : Cursor raw.Scope) (g : graph.Graph) :=
  lower.append_loop5 it t g r.unit r.nodes r.bodies r.bundles r.patterns r.chains
    tree.nodes tree.bundles tree.links tree.bodies tree.patterns tree.groups

def enumerated {α : Type} (xs : Vec α) : Cursor α := ⟨⟨alloc.vec.Vec.deref xs,0⟩,0#usize⟩

theorem iterates {α : Type} (v : Vec α) : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by simp [Rest]

theorem tables {u : graph.Unit} {g : graph.Graph} {t : Slice U16} {d : raw.Document}
    (index : Indexed g.names) (fits : FitsTables u g t d) :
    ∃ a, Rebased (baseOf u g) t d a ∧ Indexed a.names ∧ Embeds g.names a.names ∧
      a.names.words.val.length ≤ g.names.words.val.length + d.tree.nodes.val.length + headCount d ∧
      a.bodies = g.bodies ∧ a.members = g.members ∧ a.next_identity = g.next_identity ∧
      Sizes g a d.tree ∧ lower.append u t d g =
        (do
          let b ← bodiesAt (baseOf u g) ⟨alloc.vec.Vec.deref d.tree.bodies,0⟩ a
          let c ← declareAt (baseOf u g) t d.tree (enumerated d.tree.bodies) b
          Result.ok (baseOf u g,c)) := by
  let r := baseOf u g
  have room := fits.names
  obtain ⟨x,v,es,get,ok,ext,count,final,all⟩ :=
    nodes (iterates d.tree.nodes) g.names g.nodes index (by omega) fits.nodes fits.forms
  let a := {g with names := x, nodes := v}
  obtain ⟨rows,rs,step,same,items⟩ :=
    rows_all (iterates d.tree.bundles) a fits.rows fits.items
  let b := {a with rows}
  obtain ⟨links,ls,next,last',pairs⟩ :=
    links_all (iterates d.tree.links) b fits.chains fits.links
  let c := {b with links}
  have space : x.words.val.length + Heads.weight d.tree.patterns.val ≤ Usize.max := by
    change x.words.val.length + headCount d ≤ Usize.max
    omega
  obtain ⟨z,run,good,old,names,frame,patterns,heads⟩ :=
    Heads.installed c ok (r := r) rfl space fits.patterns fits.heads
  have data : z.nodes = v ∧ z.rows = rows ∧ z.links = links ∧
      z.bodies = g.bodies ∧ z.members = g.members ∧ z.next_identity = g.next_identity := by
    rw [frame]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have es' : Section r.nodes d.tree.nodes.val z.nodes.val (Node r t d z.names) := by
    rw [data.1]
    exact (sectionOf (b := r.nodes) all rfl final).map (fun _ _ h => h.later old)
  have rs' : Section r.bundles d.tree.bundles.val z.rows.val
      (fun p q => List.Forall₂ (Edge r.nodes) p.val q.val) := by
    rw [data.2.1]
    exact sectionOf items rfl same
  have ls' : Section r.chains d.tree.links.val z.links.val
      (fun p q => List.Forall₂ (Link r) p.val q.val) := by
    rw [data.2.2.1]
    exact sectionOf pairs rfl last'
  change z.names.words.val.length ≤ x.words.val.length + headCount d at names
  refine ⟨z,⟨es',rs',ls',heads⟩,good,ext.trans old,by omega,data.2.2.2.1,data.2.2.2.2.1,
    data.2.2.2.2.2,?_,?_⟩
  · exact ⟨by rw [data.1,final,List.length_append,←all.length_eq],
      by rw [data.2.1,same,List.length_append,←items.length_eq],patterns⟩
  unfold storeNodes at get
  unfold rowsAt at step
  unfold linksAt at next
  unfold Heads.store at run
  simp only [r,c,b,a,baseOf] at get step next run
  simp [lower.append,core.slice.Slice.iter,get,step,next,run,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bodiesAt,declareAt,enumerated,baseOf]

end RustM4.Lowering
