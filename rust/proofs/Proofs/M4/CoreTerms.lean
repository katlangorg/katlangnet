import Proofs.M4.CoreBridge

/-! Interpretation of the written body for the grouping judgement.
The source is used for representability. In the conclusion every
constructor is read from the actual graph on its own. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel RustM3 Lowering

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g : graph.Graph}

theorem plainSlot (link : Linked r t d g) {i s j}
    (rawBody : Storage.Reads d.tree (.body i) (.scope s)) (pos : Edge r.bodies i j)
    (free : r.bodies.val + i.val ∉ touched r d.tree d.tree.bodies.val) : Plain g j := by
  cases rawBody with
  | body get _ _ _ => exact link.untouched _ _ get _ pos free

set_option maxHeartbeats 3200000 in
theorem translate (link : Linked r t d g) (slots : SeparateUses r d.tree d.root) {key observed}
    (read : Storage.Reads d.tree key observed) :
    Domain t d observed → Translated r t d g key observed := by
  induction read <;> intro ok <;> simp only [Translated] at *
  case node get _ ih =>
    cases ok with
    | node good =>
      intro live j pos
      obtain ⟨entry,atNode,body⟩ := link.tables.nodes _ _ get
      obtain ⟨e,seen⟩ := ih good (live _ get) (slots.children _ (List.mem_of_getElem? get)) _ body.1
      unfold Edge at pos
      exact ⟨e,.node (by rw [pos];exact atNode) seen⟩
  case num =>
    cases ok with
    | number present =>
      intro _ _ q image
      cases image with
      | number get bound record =>
        obtain ⟨a,found,k,eq⟩ := present
        cases Option.some.inj (found.symm.trans get)
        rw [Nat.mul_comm _ k] at eq
        exact ⟨.num k,.number ⟨false,_,_,k,bound,record,eq,rfl⟩⟩
  case string =>
    cases ok with
    | string exact' =>
      intro _ _ q image
      cases image with
      | string word =>
        obtain ⟨s,spelling⟩ := sourceWord (g := g) exact' word
        exact ⟨_,.text spelling⟩
  case boolean =>
    intro _ _ q image
    cases image
    exact ⟨_,.bool⟩
  case empty =>
    intro _ _ q image
    cases image
    exact ⟨_,.empty⟩
  case resolve =>
    cases ok with
    | read exact' =>
      intro _ _ q image
      cases image with
      | resolve word =>
        obtain ⟨s,spelling⟩ := sourceWord (g := g) exact' word
        exact ⟨_,.read spelling⟩
  case load => cases ok
  case placeholder => cases ok
  case grace => cases ok
  case block rawBody ih =>
    cases ok with
    | block good =>
      intro free rows q image
      cases image with
      | block atBody =>
        obtain ⟨a,seen⟩ := ih good rows _ atBody
        exact ⟨_,.block (plainSlot link rawBody atBody free) seen⟩
  case capture _ ih =>
    cases ok with
    | capture good =>
      intro _ live q image
      cases image with
      | capture atRows =>
        obtain ⟨a,seen⟩ := ih good live _ atRows
        exact ⟨_,.capture seen⟩
  case list _ ih =>
    cases ok with
    | list good =>
      intro _ live q image
      cases image with
      | list atRows =>
        obtain ⟨a,seen⟩ := ih good live _ atRows
        exact ⟨_,.list seen⟩
  case call _ _ left right =>
    cases ok with
    | call f args =>
      intro _ live q image
      cases image with
      | call atF atArgs =>
        obtain ⟨_,callee⟩ := left f live.1 _ atF
        obtain ⟨_,rows⟩ := right args live.2 _ atArgs
        exact ⟨_,.call callee rows⟩
  case dot _ _ _ l m n =>
    cases ok with
    | dot a b c e =>
      intro _ live q image
      cases image with
      | dot recv word args alt =>
        obtain ⟨_,obj⟩ := l a live.1 _ recv
        obtain ⟨_,text⟩ := sourceWord (g := g) b word
        obtain ⟨_,ps⟩ := m c live.2.1 _ args
        obtain ⟨_,fallback⟩ := n e live.2.2 _ alt
        exact ⟨_,.dot obj text ps fallback⟩
  case project _ _ left right =>
    cases ok with
    | project f args =>
      intro _ live q image
      cases image with
      | project atF atArgs =>
        obtain ⟨_,receiver⟩ := left f live.1 _ atF
        obtain ⟨_,rows⟩ := right args live.2 _ atArgs
        exact ⟨_,.project receiver rows⟩
  case spread _ ih =>
    cases ok with
    | spread good =>
      intro _ live q image
      cases image with
      | spread pos =>
        obtain ⟨_,operand⟩ := ih good live _ pos
        exact ⟨_,.spread operand⟩
  case unary _ ih =>
    cases ok with
    | unary op good =>
      intro _ live q image
      cases image with
      | unary pos =>
        obtain ⟨_,operand⟩ := ih good live _ pos
        exact ⟨_,.unary op operand⟩
  case binary _ _ l r' =>
    cases ok with
    | binary op a b =>
      intro _ live q image
      cases image with
      | binary x y =>
        obtain ⟨_,lhs⟩ := l a live.1 _ x
        obtain ⟨_,rhs⟩ := r' b live.2 _ y
        exact ⟨_,.binary op lhs rhs⟩
  case comparison _ _ l r' =>
    cases ok with
    | comparison a b =>
      intro _ live q image
      cases image with
      | chain x y =>
        obtain ⟨_,first⟩ := l a live _ x
        obtain ⟨_,others⟩ := r' b _ y
        exact ⟨_,.comparison first others⟩
  case bundle get _ ih =>
    intro live j pos
    obtain ⟨_,atB,items⟩ := link.tables.rows _ _ get
    obtain ⟨_,rows⟩ := ih ok (live _ get) _ items
    unfold Edge at pos
    exact ⟨_,.bundle (by rw [pos];exact atB) rows⟩
  case absent =>
    intro _ v pos
    cases v
    · exact ⟨_,.absent⟩
    cases pos
  case present _ ih =>
    cases ok with
    | present good =>
      intro live v pos
      cases v
      · cases pos
      obtain ⟨_,rows⟩ := ih good live _ pos
      exact ⟨_,.present rows⟩
  case rows_nil =>
    intro _ v stored
    cases stored
    exact ⟨_,.nil⟩
  case rows_cons _ _ l r' =>
    cases ok with
    | cons a b =>
      intro live v stored
      cases stored with
      | cons pos tail =>
        obtain ⟨_,first⟩ := l a (live _ List.mem_cons_self) _ pos
        obtain ⟨_,rest⟩ := r' b (fun _ inTail => live _ (List.mem_cons_of_mem _ inTail)) _ tail
        exact ⟨_,.cons first rest⟩
  case chain get _ ih =>
    intro j pos
    obtain ⟨_,atChain,items⟩ := link.tables.links _ _ get
    obtain ⟨_,links⟩ := ih ok (slots.links _ (List.mem_of_getElem? get)) _ items
    unfold Edge at pos
    exact ⟨_,.chain (by rw [pos];exact atChain) links⟩
  case links_nil =>
    intro _ v stored
    cases stored
    exact ⟨_,.links_nil⟩
  case links_cons _ _ l r' =>
    cases ok with
    | links_cons cmp a b =>
      intro live v stored
      cases stored with
      | cons item tail =>
        obtain ⟨_,operand⟩ := l a (live _ List.mem_cons_self) _ item.2
        obtain ⟨_,rest⟩ := r' b (fun _ inTail => live _ (List.mem_cons_of_mem _ inTail)) _ tail
        exact ⟨_,.links_cons (by rw [←item.1];exact cmp) operand rest⟩
  case body get _ _ _ open' decls output =>
    cases ok with
    | body o k e =>
      intro checked j pos
      obtain ⟨_,all⟩ := link.shells
      obtain ⟨b,found,fields⟩ := all _ _ get
      have atBody : g.bodies.val[j.val]? = some b := by unfold Edge at pos; rwa [pos]
      obtain ⟨_,views⟩ := open' o (checked _ get).1 _ fields.1.2.1
      obtain ⟨_,people⟩ := decls k (slots.members _ (List.mem_of_getElem? get)) _ _ (link.members _ _ get j _ pos atBody)
      obtain ⟨_,rows⟩ := output e (checked _ get).2 _ fields.1.2.2
      exact ⟨_,.body atBody views people rows⟩
  case decls_nil =>
    intro _ owner ms rel
    cases rel
    exact ⟨_,.members_nil⟩
  case decls_cons one _ l r' =>
    cases ok with
    | members_cons a b =>
      intro free owner ms rel
      cases rel with
      | cons item tail =>
        obtain ⟨_,prop⟩ := l a (free _ List.mem_cons_self) _ _ item
        obtain ⟨_,rest⟩ := r' b (fun p h => free p (List.mem_cons_of_mem _ h)) _ _ tail
        exact ⟨_,.members_cons prop rest⟩
      | assignment =>
        cases one
        cases a
  case property rawBody child =>
    cases ok with
    | property exact' good =>
      intro free owner m rel
      cases rel with
      | property get word pos =>
        obtain ⟨_,text⟩ := sourceWord (g := g) exact' word
        obtain ⟨_,body⟩ := child good free.2 _ pos
        exact ⟨_,.property get text (plainSlot link rawBody pos free.1) body⟩
  case assignment => cases ok
  case group get branches _ih =>
    apply group slots (.group get branches) ok
    intro c lookup good
    cases Option.some.inj (lookup.symm.trans get)
    exact _ih good
  case branches_nil =>
    intro _ xs placed
    cases placed
    exact ⟨[],.arms_nil,.nil⟩
  case branches_cons _ _ first others =>
    cases ok with
    | arms_cons one more =>
      intro used xs placed
      cases placed with
      | cons root tail =>
        obtain ⟨b,head,seen⟩ := first one (used _ List.mem_cons_self) _ root
        obtain ⟨bs,rest,agree⟩ := others more (fun c h => used c (List.mem_cons_of_mem _ h)) _ tail
        exact ⟨b::bs,.arms_cons head rest,.cons seen agree⟩
  case clause patterns body _ ih =>
    cases ok with
    | arm clean good nested =>
      intro used x shape
      obtain ⟨v,ps,found,match',decoded⟩ := Heads.project link.tables.heads patterns shape.2.1 good
      obtain ⟨a,view⟩ := ih nested used _ shape.1
      have recovered := shape.2.2.2.2.2
      exact ⟨_,.arm (recovered.trans clean) found decoded view,clean,
        ⟨_,_,body,shape.1,view⟩,ps,match',rfl⟩

end RustM4.CoreView
