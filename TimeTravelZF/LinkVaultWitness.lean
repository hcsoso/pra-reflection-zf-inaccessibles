import TimeTravelZF.LinkVaultIssue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
variable {driver : Program 4}

def witnessFacts (en : Proof Δ (enabled witnessRule Replace.scanner x ctx)) :
    Proof Δ (.conj (.eq x (unaryCell 6 (argument x) ctx (lhs x)))
      (.conj (present ctx (tagTerm 10 (argument x)))
        (provesAt Replace.scanner (lhs x) (push (argument x) (imageOf Commute.targetLift ctx))))) := by
  let ys : Fin 2 → Term n := Fin.cases (argument x) (Fin.cases ctx Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) ys) (argument x)) := .equation (.proj 0 ys)
  have t : Proof Δ (.eq (.app (.proj 1) ys) ctx) := .equation (.proj 1 ys)
  exact unaryElim (j := 6) (principal := fixed 10 (.proj 0)) (child := witnessChild) en
    (fixedEq 10 h) (binaryComp .nodeCode _ _ ys h (unaryComp (imageP Commute.targetLift) _ ys t))

def witnessValue (ctx xs d : Term n) := Exit.get ctx xs (tagTerm 10 d)

def witnessEq (d ctx l pc w xs : Term n) :
    let v := witnessValue ctx xs d
    Proof Δ (.eq (.unary structuralControl (control 6 d ctx l pc w xs))
      (child l pc (Env.extended false w (lhs v)) (push (rhs v) xs))) := by
  let c := control 6 d ctx l pc w xs
  let ys := Exit.env c
  have e := project (Δ := Δ) .one 6 d ctx l .zero pc w xs
  have op : Proof Δ (.eq (.app opcode ys) (.numeral 6)) := e.tag
  have data := moreEq (e.read (tagged 10 (q := operand) (c := c) e.data))
  have fields := binaryComp .pairCode _ _ ys
    (binaryComp (extendFrame false) frameP _ ys e.frameEq (unaryComp .leftCode _ ys data))
    (binaryComp .nodeCode _ slotsP ys (unaryComp .rightCode _ ys data) e.slots)
  exact binaryComp .pairCode _ _ ys (Reindex.header _ _ _ _ _ _ _)
    (skipLt 2 4 _ op (skipLt 4 2 _ op (takeLt 6 _ op fields)))

def witnessReady (st : Funding.Ready Δ driver p i g s (unaryCell 6 d ctx l) pc w xs) :
    let v := witnessValue ctx xs d
    Funding.Ready Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l pc (Env.extended false w (lhs v)) (push (rhs v) xs) := by
  have room := enough st.funds.localBound
  have sync := st.site.sync.forward (Reindex.padding (op := 6) (by decide)
    st.site.sync.state room (witnessEq d ctx l pc w xs))
  exact ⟨⟨sync,Placement.unary (u := tagTerm 6 d) (ctx := ctx) st.site.here⟩,
    Funding.unary (u := tagTerm 6 d) (ctx := ctx) st.funds (afterBirth _ g .one room)⟩

def State.witness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx)) :
    let d := argument x
    let v := witnessValue ctx xs d
    let N := (source driver).budget p
    let next := board N g s
    Opened Δ driver p (.unary .succ i) (moveList g s) next (lhs x)
      (push d (imageOf Commute.targetLift ctx)) pc (Env.extended false w (lhs v)) (push (rhs v) xs) book log ×
    Proof Δ (Vault.valid N p next log vault) ×
    Proof Δ (Cert.valid (world N p next) (scope log) (tagTerm 10 d) v (pick ctx kids (tagTerm 10 d))) := by
  have info := witnessFacts en
  have run := (old.rewrite (Proof.conjLeft info)).live.state.run
  have pos := memberBridge (Proof.conjLeft (Proof.conjRight info))
  exact ⟨⟨witnessReady run.state.checked.state,Library.promote (.conjRight (.conjRight info)),
    Ledger.draw (index s g) .one run.state.pages,run.history,old.live.state.sites⟩,
    draw (index s g) .one old.saved,lookup (drawList (index s g) .zero old.live.certs) pos⟩

/-- Keep the two obligations independent. Lifting the old context
does not consume the new evidence. -/
structure Lifted (Δ : List (Formula n)) (N p s log ctx xs a refs kids : Term n) where
  inputs : Proof Δ (aligned Annotation.test (world N p s) (imageOf Commute.targetLift ctx) xs a)
  links : Proof Δ (availableNow log (imageOf Commute.targetLift ctx) a refs)
  certs : Proof Δ (covers (world N p s) (scope log) (imageOf Commute.targetLift ctx) xs kids)

def State.finishWitness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx))
    (tail : Lifted Δ ((source driver).budget p) p (board ((source driver).budget p) g s)
      log ctx xs t u v)
    (head : Proof Δ (Cert.valid (world ((source driver).budget p) p (board ((source driver).budget p) g s))
      (scope log) (argument x) (rhs (witnessValue ctx xs (argument x))) c)) :
    let d := argument x
    let y := witnessValue ctx xs d
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push d (imageOf Commute.targetLift ctx)) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) t) book log (push (pointer c) u) (push c v) vault := by
  have opened := old.witness en
  have info := Cert.read head
  have rows := Inputs.extend tail.inputs (Proof.conjLeft info)
  have links := Inputs.extend tail.links (Proof.conjLeft (Proof.conjRight info))
  exact ⟨⟨opened.1.finish rows links,addHead tail.certs head⟩,opened.2.1⟩

def State.recoverWitness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx))
    (tail : Lifted Δ ((source driver).budget p) p (board ((source driver).budget p) g s)
      log ctx xs t u v) :
    let d := argument x
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      (lhs x) (push d (imageOf Commute.targetLift ctx)) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) t) book log (push (pointer c) u) (push c v) vault := by
  have data := Transport.openBody (old.witness en).2.2 (headEq _ _)
  exact old.finishWitness en tail (relabel (tailEq _ _) (.refl _) (Proof.conjRight data))

def State.witnessLegal (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault) :
    Proof Δ (.imp (enabled witnessRule Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))) :=
  .impIntro (((old.extend _).witness (branchAssumption _)).1.ready.site.sync.legal)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
