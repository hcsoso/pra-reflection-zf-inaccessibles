import TimeTravelZF.BoundaryCommandRun
import TimeTravelZF.BoundaryBookReplay
import TimeTravelZF.BoundaryLocalRoof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

open Aux Lowering
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (form)
variable {α υ depth nums : Nat} {child : Aux.Tree} {Γ : Aux.Ctx} {pc env : Term n}

def higherBody (α υ : Nat) : Aux.F :=
  .conj (.prec 0 (υ+1)) (.conj (.roof 0) (.prec (α+1) 0))

def witnessSite (α υ depth nums : Nat) (child : Aux.Tree) (Γ : Aux.Ctx) : Site :=
  ⟨.witness (higherBody α υ) child,depth,nums,Γ⟩

def boundaryIndex (pc : Term n) :=
  Term.unary .pred (snd (tl (fst (tl (argument pc)))))
def inputIndex (pc : Term n) :=
  Term.unary .pred (fst (tl (snd (tl (snd (tl (argument pc)))))))

def payloadEq {tagNo : Nat} (e : Proof Δ (.eq t (tagTerm tagNo a))) :
    Proof Δ (.eq (tl t) a) :=
  (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)

def readBody (atPC : Proof Δ (.eq pc (code (witnessSite α υ depth nums child Γ)))) :
    Proof Δ (.eq (argument pc) (val (form (higherBody α υ)))) := by
  let body := higherBody α υ
  have raw := atPC.eqTrans (Library.Encode.one 6 (Library.Encode.ident (form body))
    (Library.Encode.ident (Source.Quote.contextP Γ))
    (Library.Encode.ident (Source.Quote.addr child (body :: Γ.map Aux.F.lift))))
  have op := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred raw)))
  exact (mapOne .rightCode (mapOne .pred op)).eqTrans (cellArgument _ _ _ _ _ _)

def splitBody {P Q : Aux.F} (e : Proof Δ (.eq t (val (form (.conj P Q))))) :
    Proof Δ (.eq (tl t) (pair (val (form P)) (val (form Q)))) :=
  payloadEq (e.eqTrans (Library.Encode.tag 9
    (Library.Encode.join (Library.Encode.ident (form P)) (Library.Encode.ident (form Q)))))

def splitPrec {a b : Nat} (e : Proof Δ (.eq t (val (form (.prec a b))))) :
    Proof Δ (.eq (tl t) (pair (.numeral a) (.numeral b))) :=
  payloadEq (e.eqTrans (Library.Encode.tag 2
    (Library.Encode.join (numeralEquation Library.Encode.args a) (numeralEquation Library.Encode.args b))))

def readIndices (atPC : Proof Δ (.eq pc (code (witnessSite α υ depth nums child Γ)))) :
    Proof Δ (.conj (.eq (boundaryIndex pc) (.numeral υ)) (.eq (inputIndex pc) (.numeral α))) := by
  have body := readBody atPC
  unfold higherBody at body
  have parts := splitBody body
  have U := rightField (splitPrec (leftField parts))
  have X := leftField (splitPrec (rightField (splitBody (rightField parts))))
  exact .conjIntro ((mapOne .pred U).eqTrans (predSucc _))
    ((mapOne .pred X).eqTrans (predSucc _))

def requestAt (pc env : Term n) := askDraw (roof (Env.get env (boundaryIndex pc)))
def witnessCode : Program 2 := Inputs.Test.term (requestAt (.var 0) (.var 1))

def witnessEq (pc env : Term n) :
    Proof Δ (.eq (.binary witnessCode pc env) (requestAt pc env)) := by
  have e : (requestAt (.var 0) (.var 1)).subst (args pc env) = requestAt pc env := by
    simp only [requestAt,askDraw,ticket,roof,Source.cell,Env.get,boundaryIndex,argument,instr,
      TreeScan.fields,hd,tl,pair,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args pc env) _

def driverAt (P E : Program 3) := witnessCode.apply₂ P E

def witnessRequest {P E : Program 3}
    (atPC : Proof Δ (.eq (.ternary P i z g) (code (witnessSite α υ depth nums child Γ))))
    (binding : Proof Δ (Travel.slot (.ternary E i z g) (.numeral υ) j)) :
    Proof Δ (.eq (.ternary (driverAt P E) i z g) (askDraw (roof j))) := by
  have read := (mapTwo getDefault (.refl _) (.conjLeft (readIndices atPC))).eqTrans (Inputs.value binding)
  exact (binaryComp witnessCode P E (triple i z g) (.refl _) (.refl _)).eqTrans
    ((witnessEq _ _).eqTrans (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .nodeCode (.refl _) read))))

variable {bs : List Bool}

def childChecked
    (path : Reach (Theory.Compile.TowerReplay.start k) bs (witnessSite α υ depth nums child Γ))
    (atPC : Proof Δ (.eq pc (code (witnessSite α υ depth nums child Γ)))) :
    Proof Δ (provesAt (Theory.Compile.TowerReplay.rules k) (lhs pc)
      (val (Source.Quote.contextP (higherBody α υ :: Γ.map Aux.F.lift)))) :=
  Theory.Compile.TowerReplay.child (side := false) path (.obj .here)
    (mapOne .leftCode (mapOne .rightCode (mapOne .pred atPC)))

def betweenEq (eq : Proof Δ (.eq s t)) (ok : Proof Δ (between k t x y j)) :
    Proof Δ (between k s x y j) := by
  have arrows := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))
  exact .conjIntro ((mapTwo (Machine.roof k) eq (.refl _)).eqTrans (.conjLeft ok))
    (.conjIntro (changeMem arrows (.conjLeft (.conjRight ok)))
      (changeMem arrows (.conjRight (.conjRight ok))))

def witnessResult (k : Nat) (driver : Program 3) (g i d b m r s pc env j x : Term n) :=
    let u := chargedBody d b m r s
    let y := width k u
    let next := here k driver g (.unary .succ i)
    Formula.conj (afterDraw k driver g i d b m r s (roof j) j .one
      (.binary (Machine.upperEdges k) u j))
      (.conj (between k next.board x y j)
        (.conj (.eq (Env.get (TreeScan.push y env) .zero) y)
          (.conj (.eq (Env.get (TreeScan.push y env) (.unary .succ (inputIndex pc))) x)
            (.eq (Env.get (TreeScan.push y env) (.unary .succ (boundaryIndex pc))) j))))

def witnessDraw {driver : Program 3}
    (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (requestAt pc env)))
    (atPC : Proof Δ (.eq pc (code (witnessSite α υ depth nums child Γ))))
    (binding : Proof Δ (Travel.slot env (.numeral υ) j))
    (input : Proof Δ (Travel.slot env (.numeral α) x))
    (board : Proof Δ (.eq (here k driver g i).board (chargedBody d b m (.unary .succ r) s)))
    (hj : Proof Δ (slotBound k j))
    (hx : Proof Δ (Internal.lower (width k (chargedBody d b m r s)) (.unary .succ x)))
    (low : Proof Δ (Internal.lower j (level k (chargedBody d b m r s) x))) :
    Proof Δ (witnessResult k driver g i d b m r s pc env j x) := by
  let u := chargedBody d b m r s
  let y := width k u
  have indices := readIndices atPC
  have U := (mapTwo getDefault (.refl _) (.conjLeft indices)).eqTrans (Inputs.value binding)
  have X := (mapTwo getDefault (.refl _) (.conjRight indices)).eqTrans (Inputs.value input)
  have ask : Proof Δ (.eq (inputAt k driver g i) (askDraw (roof j))) :=
    cmd.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo .nodeCode (.refl _) U)))
  have step := draw old ask board (roofPlan u (withinPrev hj))
  have same := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have edges := intermediate (header g).budget (here k driver g i).log hj hx low
  exact .conjIntro step (.conjIntro (betweenEq same edges)
    (.conjIntro (Env.first y env) (.conjIntro ((Env.next y env _).eqTrans X)
      ((Env.next y env _).eqTrans U))))

namespace Located
open Theory.Compile.TowerReplay (start locate locateEq point atSite rules)

def branch (k : Nat) (bs : List Bool) (E : Program 3) := driverAt (locate k bs) E

def branchEq (k : Nat) (bs : List Bool) (E : Program 3) (i z g : Term n) :
    Proof Δ (.eq (.ternary (branch k bs E) i z g) (requestAt (point k bs) (.ternary E i z g))) :=
  (binaryComp witnessCode (locate k bs) E (triple i z g)
    (locateEq k bs _) (.refl _)).eqTrans (witnessEq _ _)

def step {driver : Program 3} {E : Program 3}
    (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k driver) g i))
    (chosen : Proof Δ (.eq (inputAt k driver g i)
      (.ternary (branch k bs E) i (regs k driver g i) g)))
    (binding : Proof Δ (Travel.slot (.ternary E i (regs k driver g i) g) (.numeral υ) j))
    (input : Proof Δ (Travel.slot (.ternary E i (regs k driver g i) g) (.numeral α) x))
    (board : Proof Δ (.eq (here k driver g i).board (chargedBody d b m (.unary .succ r) s)))
    (hj : Proof Δ (slotBound k j))
    (hx : Proof Δ (Internal.lower (width k (chargedBody d b m r s)) (.unary .succ x)))
    (low : Proof Δ (Internal.lower j (level k (chargedBody d b m r s) x))) :
    Proof Δ (.conj (witnessResult k driver g i d b m r s (point k bs)
      (.ternary E i (regs k driver g i) g) j x)
      (provesAt (rules k) (lhs (point k bs))
        (val (Source.Quote.contextP (higherBody α υ :: Γ.map Aux.F.lift))))) :=
  .conjIntro (witnessDraw old (chosen.eqTrans (branchEq k bs E _ _ _)) (atSite path)
    binding input board hj hx low) (childChecked path (atSite path))

end Located
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
