import TimeTravelZF.LinkVaultBookWitness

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
def numberValueAt (ctx xs d : Term n) := Exit.get ctx xs (tagTerm 11 d)

def numberOpenEq (d ctx l pc w xs : Term n) :
    let v := numberValueAt ctx xs d
    Proof Δ (.eq (.unary structuralControl (control 8 d ctx l pc w xs))
      (child l pc (Env.extended true w (lhs v)) (push (rhs v) xs))) := by
  let c := control 8 d ctx l pc w xs
  let ys := Exit.env c
  have e := project (Δ := Δ) .one 8 d ctx l .zero pc w xs
  have op : Proof Δ (.eq (.app opcode ys) (.numeral 8)) := e.tag
  have data := moreEq (e.read (tagged 11 (q := operand) (c := c) e.data))
  have fields := binaryComp .pairCode _ _ ys
    (binaryComp (extendFrame true) frameP _ ys e.frameEq (unaryComp .leftCode _ ys data))
    (binaryComp .nodeCode _ slotsP ys (unaryComp .rightCode _ ys data) e.slots)
  exact binaryComp .pairCode _ _ ys (Reindex.header _ _ _ _ _ _ _)
    (skipLt 2 6 _ op (skipLt 4 4 _ op (skipLt 7 1 _ op fields)))

def numberReady (st : Funding.Ready Δ driver p i g s (unaryCell 8 d ctx l) pc w xs) :
    let v := numberValueAt ctx xs d
    Funding.Ready Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l pc (Env.extended true w (lhs v)) (push (rhs v) xs) := by
  have room := enough st.funds.localBound
  have sync := st.site.sync.forward (Reindex.padding (op := 8) (by decide)
    st.site.sync.state room (numberOpenEq d ctx l pc w xs))
  exact ⟨⟨sync,Placement.unary (u := tagTerm 8 d) (ctx := ctx) st.site.here⟩,
    Funding.unary (u := tagTerm 8 d) (ctx := ctx) st.funds (afterBirth _ g .one room)⟩

open Library Library.Encode Source.Quote
variable {R : Formula n} {idx o m : Nat} {path : List Bool} {Γ : Ctx}
def State.shiftNumbers (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (same : Builds Δ (Encode.env Γ) ctx) :
    Rows.Pack Δ ((source driver).budget p) p (board ((source driver).budget p) g s) log
      (val (Encode.env (Γ.map F.liftN))) xs a refs (Rows.updated F.liftN Γ kids) := by
  have run := old.live.state.run
  have base : Rows.Pack Δ ((source driver).budget p) p (board ((source driver).budget p) g s)
      log ctx xs a refs kids :=
    ⟨Annotation.draw (index s g) .zero run.state.checked.inputs,run.active,
      drawList (index s g) .zero old.live.certs⟩
  exact Rows.shift F.liftN (fun A => Signature.numbers A nextVar) Γ
    (base.move same.symmEq (.refl _) (.refl _) (.refl _) (.refl _))

def State.quotedNumber (old : State Δ driver p i g s (unaryCell 8 d ctx l) ctx pc w xs a book log refs kids vault)
    (same : Builds Δ (Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 11 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Encode.env (Γ.map F.liftN)))))) :
    let y := numberValueAt ctx xs d
    let c := lhs (pick ctx kids (tagTerm 11 d))
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Encode.env (Γ.map F.liftN)))) pc (Env.extended true w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.liftN Γ kids)) vault := by
  have run := old.live.state.run
  let y := numberValueAt ctx xs d
  have opened : Opened Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l (push d (val (Encode.env (Γ.map F.liftN))))
      pc (Env.extended true w (lhs y)) (push (rhs y) xs) book log :=
    ⟨numberReady run.state.checked.state,child,Ledger.draw (index s g) .one run.state.pages,
      run.history,old.live.state.sites⟩
  have oldRows := old.shiftNumbers same
  have sourceCert := Cert.lookup (drawList (index s g) .zero old.live.certs) pos
  have data := Transport.openNumber sourceCert (headEq _ _)
  have head := relabel (tailEq _ _) (.refl _) (Proof.conjRight data)
  have info := Cert.read head
  have rows := Inputs.extend oldRows.ann (Proof.conjLeft info)
  have links := Inputs.extend oldRows.links (Proof.conjLeft (Proof.conjRight info))
  exact ⟨⟨opened.finish rows links,addHead oldRows.certs head⟩,draw (index s g) .one old.saved⟩

def atNumberWitness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) (A : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.witnessN A u,o,m,Γ⟩)
    (ok : (Tree.witnessN A u).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have shape := Encode.one 8 ea same (Encode.ident (addr u (A :: Γ.map F.liftN)))
  have active := (old.extend test).rewrite (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 11 ea))
  have child := Encode.accept (Δ := test :: Δ) lt (h.append (.num .here))
  exact .impIntro (step (active.quotedNumber (Γ := Γ) same hit
    (transport (.refl _) (cons ea (Encode.ident (Encode.env (Γ.map F.liftN)))).symmEq child)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
