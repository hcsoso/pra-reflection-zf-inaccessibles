import TimeTravelZF.LinkPair

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def payload (ctx xs d : Term n) := tl (Exit.get ctx xs (tagTerm 9 d))
def projected (ctx xs d : Term n) :=
  push (fst (payload ctx xs d)) (push (snd (payload ctx xs d)) xs)

def projectedPair (sel : Proof Δ (selected ctx xs (tagTerm 9 d) (evidencePair a b))) :
    Proof Δ (.eq (projected ctx xs d) (push a (push b xs))) := by
  have e := (mapOne .rightCode (mapOne .pred (getEq sel))).eqTrans (tailEq _ _)
  exact mapTwo .nodeCode ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
    (mapTwo .nodeCode ((mapOne .rightCode e).eqTrans (pairFields.right _ _)) (.refl _))

def projectEq (d ctx l pc w xs : Term n) :
    Proof Δ (.eq (.unary structuralControl (control 3 d ctx l pc w xs))
      (child l pc w (projected ctx xs d))) := by
  let c := control 3 d ctx l pc w xs
  let ys := Exit.env c
  have e := project (Δ := Δ) .one 3 d ctx l .zero pc w xs
  have op : Proof Δ (.eq (.app opcode ys) (.numeral 3)) := e.tag
  have read := moreEq (e.read (tagged 9 (q := operand) (c := c) e.data))
  have data := binaryComp .nodeCode _ _ ys (unaryComp .leftCode _ ys read)
    (binaryComp .nodeCode _ slotsP ys (unaryComp .rightCode _ ys read) e.slots)
  exact binaryComp .pairCode _ _ ys (Reindex.header _ _ _ _ _ _ _)
    (skipLt 2 1 _ op (takeLt 3 _ op (binaryComp .pairCode frameP _ ys e.frameEq data)))

variable {driver : Program 4}

def physical (state : Funding.Ready Δ driver p i g s (unaryCell 3 d ctx l) pc w xs) :
    Funding.Ready Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l pc w (projected ctx xs d) := by
  have room := enough state.funds.localBound
  have sync := state.site.sync.forward (Reindex.padding (op := 3) (by decide)
    state.site.sync.state room (projectEq d ctx l pc w xs))
  exact ⟨⟨sync,Placement.unary (u := tagTerm 3 d) (ctx := ctx) state.site.here⟩,
    Funding.unary (u := tagTerm 3 d) (ctx := ctx) state.funds (afterBirth _ g .one room)⟩

/-- The draw and scanner step are independent of the recursive typing
obligation for the two projected values. -/
structure Opened (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs book log : Term n) where
  ready : Funding.Ready Δ driver p i g s x pc w xs
  tree : Proof Δ (provesAt Library.rule x ctx)
  pages : Proof Δ (Ledger.valid ((source driver).budget p) p s book)
  history : Proof Δ (History.consistent book log)
  sites : Proof Δ (Sites.valid Library.rule log)

def Verified.unpack (old : Verified Δ driver p i g s x ctx pc w xs a book log refs)
    (en : Proof Δ (enabled unpackRule Replace.scanner x ctx)) :
    let d := argument x
    Opened Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) (lhs x) (push (fst d) (push (snd d) ctx))
      pc w (projected ctx xs d) book log := by
  have facts := unpackElim en
  have state := old.rewrite (Proof.conjLeft facts)
  exact ⟨physical state.run.state.checked.state,Library.promote (.conjRight (.conjRight facts)),
    Ledger.draw (index s g) .one old.run.state.pages,old.run.history,old.sites⟩

def Opened.finish (st : Opened Δ driver p i g s x ctx pc w xs book log)
    (data : Proof Δ (aligned Annotation.test (Annotation.world ((source driver).budget p) p s) ctx xs a))
    (live : Proof Δ (availableNow log ctx a refs)) :
    Verified Δ driver p i g s x ctx pc w xs a book log refs :=
  ⟨⟨⟨⟨st.ready,data⟩,st.pages⟩,st.history,live⟩,st.sites,st.tree⟩

def Verified.unpackLegal (old : Verified Δ driver p i g s x ctx pc w xs a book log refs) :
    Proof Δ (.imp (enabled unpackRule Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))) :=
  .impIntro (((old.extend _).unpack (branchAssumption _)).ready.site.sync.legal)

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
