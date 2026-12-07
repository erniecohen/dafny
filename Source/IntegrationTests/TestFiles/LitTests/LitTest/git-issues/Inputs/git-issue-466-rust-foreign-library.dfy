module {:extern "NativeBase"} Base {
  import Peer
  import Third
  trait Protocol<T> {
    function Foreign(x:T): (r:T) ensures r==x
    method Pair(x:T) returns (a:T,b:int) ensures a==x && b==29
    function Generated(x:T): (r:T) ensures r==x
  }
  class {:extern} Storage<T> extends Protocol<T> {
    var value: int
    constructor Init(n:int) ensures value==n { value:=n; }
    function Read():int reads this { value }
    method Bump(n:int) modifies this ensures value==old(value)+n { value:=value+n; }
    function {:extern "NativeEcho"} Foreign(x:T):(r:T) ensures r==x
    method {:extern "NativePair"} Pair(x:T) returns (a:T,b:int) ensures a==x && b==29
    function Generated(x:T):(r:T) ensures r==x { Foreign(x) }
  }
  const Start: int := Peer.Seed + 1
  datatype Tree = Leaf(value:int) | Node(branch:Peer.Branch)
  newtype Tiny = n:int | n==5 witness 5
  function Value(n:nat):int decreases n { if n==0 then 3 else Peer.Value(n-1) }
}
module Peer {
 import Base
 import Third
 const Seed:int := Third.Seed + 1
 datatype Branch = Wrap(twig:Third.Twig)
 function Value(n:nat):int decreases n { if n==0 then 7 else Third.Value(n-1) }
}
module Third {
 import Base
 const Seed:int := 40
 datatype Twig = More(tree:Base.Tree)
 function Value(n:nat):int decreases n { if n==0 then 9 else Base.Value(n-1) }
}
module Refined refines Base {
 class Storage<T> ... {
  var added:int
  constructor Init... { added:=19; ...; }
 }
}
module Again refines Refined { }
module {:extern "Qualified", "Foreign.Space"} Qualified {
  import Base
  import QualifiedPeer
  class {:extern "Foreign.Space", "Actual"} QualifiedStorage {
    constructor {:extern} ()
    function Local(): int { Base.Value(0) }
  }
}
module QualifiedPeer {
 import Qualified
 class {:extern "Foreign.Extra", "OtherActual"} Other {
  constructor {:extern} ()
  function Local():int { 5 }
 }
 class {:extern "Foreign.Extra", "Opaque"} Opaque {
  constructor {:extern} ()
  function {:extern} Read(): (r:int) ensures r==7
 }
}
