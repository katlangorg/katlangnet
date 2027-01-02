import Proofs.M4.SourceClauseArrivalDiagonal

/-! Follow a raw declaration to the request of its target. The parent
of that request is a body even when lowering inserts a family between
the source declaration and its branches. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Lowering SourceAdmission SourceAdmission.SourceBranches
open SourceImage.Discovery SourceDeclaredJobs

variable {g h : graph.Graph} {r : lower.Region} {t : Slice U16} {tree : raw.Tree}
  {owner root : graph.Instance} {m : graph.Member}

def Asked (g : graph.Graph) (root i : graph.Instance) :=
  ∃ (j : graph.Instance) (a : graph.Algorithm), g.bodies.val[j.val]? = some a ∧
    Needed g root (.body j) ∧ Job.body i ∈ contents g a

private def MemberAt (h : graph.Graph) (root : graph.Instance) (m : graph.Member) :=
  ∀ p, h.members.val[m.val]? = some p → Asked h root p.body

private theorem asked_arm {group : raw.Clauses} {id : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[id.val]? = some a) (arms : Lowering.Arms r group id a)
    (live : Asked g root id) {x} (hit : x ∈ a.arms.val) :
    Asked g root x.body := by
  obtain ⟨_,shape⟩ := arms
  split at shape
  · obtain ⟨_,_,sole,here,_⟩ := shape
    rw [sole,List.mem_singleton] at hit
    rwa [hit,here]
  obtain ⟨j,b,get,seen,mem⟩ := live
  refine ⟨id,a,read,.next (.body get) seen mem,?_⟩
  simp only [contents,shape.1]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hit,rfl⟩)

private theorem direct {q} (placed : CoreView.Direct r t tree g owner q m)
    (live : MemberAt g root m) :
    ∀ b ∈ destinations tree q, ∃ j, Edge r.bodies b j ∧ Asked g root j := by
  intro b hit
  cases placed with
  | property read _ edge =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,edge,live _ read⟩
  | @group _ _ _ _ _ _ _ a get _ read _ body arms _ =>
    simp only [destinations,get,Option.map_some,Option.getD_some] at hit
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp hit
    obtain ⟨k,inside,rfl⟩ := List.mem_iff_getElem.mp seen
    have valid : k < a.arms.val.length := by rwa [←arms.1.length_eq]
    exact ⟨a.arms.val[k].body,(arms.1.get inside valid).1,
      asked_arm body arms (live _ read) (List.getElem_mem valid)⟩

private theorem requests {ds : List raw.Declaration} {ms : List graph.Member}
    (placed : CoreView.Declarations r t tree g owner ds ms)
    (live : ∀ m ∈ ms, MemberAt g root m) :
    ∀ q ∈ ds, ∀ b ∈ destinations tree q, ∃ j, Edge r.bodies b j ∧ Asked g root j := by
  induction placed with
  | nil => simp
  | cons first _ ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact direct first (live _ (List.mem_cons_self ..))
    exact ih (fun m mem => live m (List.mem_cons_of_mem _ mem)) q tail
  | assignment packed _ ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl | tail
    · obtain ⟨_,m,_,_,_,_,_,rfl,read,_,edge,_⟩ := packed
      intro b seen
      obtain rfl := List.mem_singleton.mp seen
      exact ⟨_,edge,live m (List.mem_append_left _ (List.mem_cons_self ..)) _ read⟩
    exact ih (fun m mem => live m (List.mem_append_right _ mem)) q tail

open ParserRoom

theorem asked {unit cap profile d} {i : graph.Instance}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (index : Words.Indexed g.names) (count : Counted g) (fit : Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (start : lower.root (baseOf unit g) d = .ok (some root))
    (use : i.val ∈ (d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map
      (g.bodies.val.length + ·)) : Asked h root i := by
  obtain ⟨_,run,_,_,linked,_⟩ := Lowering.append index count fit
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans call))).2] at linked
  obtain ⟨k,mem,eq⟩ := List.mem_map.mp use
  obtain ⟨s,scope,decl⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,hit,rawAt⟩ := List.mem_flatMap.mp decl
  rw [←(prior% SourceDeclaredUses SourceAdmission.SourceDeclaredUses.addressed) q] at rawAt
  obtain ⟨b,chosen,rfl⟩ := List.mem_map.mp rawAt
  obtain ⟨n,get⟩ := List.mem_iff_getElem?.mp scope
  obtain ⟨id,rfl⟩ := Lowering.address
    ((List.getElem?_eq_some_iff.mp get).choose.trans_le d.tree.bodies.property)
  have path := Expansion.ParserJobs.source_documents.2.2 _ _ _ _ read clean id s get
    (List.ne_nil_of_mem hit)
  obtain ⟨j,a,live,stored,edge,_,kind⟩ :=
    (prior% SourceWrittenPaths SourceAdmission.SourceBranches.Pursued.scope)
      index fit call linked get (path.translate read index fit call linked start)
  have ms := linked.members _ _ get _ _ edge stored
  have visits : ∀ m ∈ a.properties.val, MemberAt h root m := by
    intro m pos p found
    refine ⟨j,a,stored,live,?_⟩
    rw [(prior% SourceWrittenPaths SourceAdmission.SourceBranches.Pursued.ordinary) h kind]
    have same : propJob h m = .body p.body := by simp only [propJob,found]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,pos,same⟩))
  obtain ⟨target,addr,reach⟩ := requests ms visits q hit b chosen
  cases UScalar.eq_of_val_eq (show target.val = i.val from (show target.val =
    g.bodies.val.length + b.val from addr).trans eq)
  exact reach

theorem Asked.apart {i} (request : Asked g root i) (one : Single g root) :
    i ≠ root ∧ ∀ (n : graph.Node) e, Needed g root (.row n) →
      g.nodes.val[n.val]? = some e → e.term ≠ .Block i := by
  obtain ⟨j,a,get,live,mem⟩ := request
  have edge : (prior% SourceEnteringTrees Configured.SourceEntering.Asks)
      g root (.body j) (.body i) := ⟨_,.body get,live,rfl,mem⟩
  refine ⟨?_,?_⟩
  · rintro rfl
    exact (prior% SourceEnteringTrees Configured.SourceEntering.unasked) one edge
  intro n e used place block
  have order : Ownership.children g e.term = some [] := by rw [block]; rfl
  have child : (prior% SourceEnteringTrees Configured.SourceEntering.Asks)
      g root (.row n) (.body i) := by
    refine ⟨_,.row place order,?_,?_,?_⟩ <;> rw [block]
    · exact used
    · rfl
    exact List.mem_cons_self
  cases (prior% SourceEnteringTrees Configured.SourceEntering.Asks.unique) edge one child

end RustM4.Configured.SourceClauseArrival
