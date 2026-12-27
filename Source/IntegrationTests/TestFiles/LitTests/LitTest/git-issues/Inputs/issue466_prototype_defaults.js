// The native base observes the generated subclass through `this`, before its
// constructor can install any instance fields.
// Use the ownership check supported by the harness's Node 16.0.0 runtime.
function nativeDefaults() {
  return {
    __default: class {},
    Cell: class NativeCell {
      constructor(value = true) {
        const prototype = Object.getPrototypeOf(this);
        if (Object.getPrototypeOf(prototype) !== NativeCell.prototype ||
            Object.prototype.hasOwnProperty.call(NativeCell.prototype, 'Written')) {
          throw new Error('generated defaults changed the native base prototype');
        }
        this.SawDefaults = this.ReadDefault === false && this.Written === false &&
          this.Inherited === false && this.Fixed === false && this.Number.isZero() && this.Items.length === 0 &&
          this.Members.length === 0 && this.Mapping.length === 0 &&
          _dafny.areEqual(this.Token, B.Token.Default()) && this.Witness.isEqualTo(7) &&
          this.Array === null && this.Reference === null &&
          this.Factory().length === 0 && this.Factory() === this.Factory() &&
          _dafny.areEqual(this.Small, B.Small.Witness) &&
          _dafny.areEqual(this.Fraction, _dafny.BigRational.ZERO) && _dafny.areEqual(this.Bits, _dafny.ZERO) &&
          (this.Character === 'D' || this.Character.value === 68) &&
          _dafny.areEqual(this.Nested, B.Box.Default(B.Box.Rtd(_dafny.Rtd_int), B.Box.Default(_dafny.Rtd_int, _dafny.ZERO))) &&
          _dafny.areEqual(this.Chain, B.CheckedChain.Default);
        if (!this.SawDefaults) throw new Error('native constructor read incorrect defaults');
        for (const field of ['_Fixed', 'ReadDefault', 'Written', '_Inherited', 'Number',
                             'Items', 'Members', 'Mapping', 'Token', 'Witness', 'Array', 'Reference',
                             'Small', 'Fraction', 'Bits', 'Character', 'Nested', 'Chain']) {
          const descriptor = Object.getOwnPropertyDescriptor(prototype, field);
          if (!descriptor || !descriptor.writable || !descriptor.configurable || descriptor.enumerable) {
            throw new Error('missing or incorrect prototype default: ' + field);
          }
          if (Object.prototype.hasOwnProperty.call(this, field)) throw new Error('premature instance field: ' + field);
        }
        // The function returns one array, which another receiver must not share.
        const factory = Object.getOwnPropertyDescriptor(prototype, 'Factory');
        if (!factory || !factory.get || !factory.set || !factory.configurable || factory.enumerable ||
            Object.prototype.hasOwnProperty.call(this, 'Factory') || prototype.Factory() === this.Factory()) {
          throw new Error('missing or shared default function');
        }
        this._Fixed = value;
        this.Written = value;
        this.Inherited = value;
        if (!Object.prototype.hasOwnProperty.call(this, 'Written') || !Object.prototype.hasOwnProperty.call(this, '_Inherited') ||
            prototype.Written !== false || prototype._Inherited !== false) {
          throw new Error('native writes did not create independent instance storage');
        }
      }
    },
    Generic: class {
      constructor(rtd) {
        if (!rtd || this.Flag !== false || this.Empty.length !== 0 || this.Factory().length !== 0 || !this.Number.isZero() ||
            !_dafny.areEqual(this.Phantom, B.Phantom.Default(_dafny.Seq))) {
          throw new Error('generic prototype default or native descriptor prefix missing');
        }
      }
    }
  };
}
let NativeDefaults = nativeDefaults();
let RefinedDefaults = nativeDefaults();
