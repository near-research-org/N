#import <UIKit/UIKit.h>

#include <math.h>

#include "n_desktop.h"

static const CGFloat NHorizontalMargin = 20;
static const CGFloat NMaximumContentWidth = 544;

static NSString *n_string(const char *text) {
    return text ? [NSString stringWithUTF8String:text] : nil;
}

@interface NMobileController : UIViewController
- (NSDictionary<NSString *, id> *)verifyActions:(NSArray<NSString *> *)actions;
@end

@implementation NMobileController {
    UIScrollView *_scroll;
    UIStackView *_stack;
    UILabel *_heading;
    NSArray<UILabel *> *_texts;
    NSArray<UIButton *> *_buttons;
    NSDictionary<NSString *, UIButton *> *_buttonByID;
    size_t _state;
}

- (void)viewDidLoad {
    [super viewDidLoad];
    self.view.backgroundColor = UIColor.systemBackgroundColor;

    _scroll = [[UIScrollView alloc] initWithFrame:CGRectZero];
    _scroll.translatesAutoresizingMaskIntoConstraints = NO;
    _scroll.contentInsetAdjustmentBehavior = UIScrollViewContentInsetAdjustmentNever;
    [self.view addSubview:_scroll];

    _stack = [[UIStackView alloc] initWithFrame:CGRectZero];
    _stack.translatesAutoresizingMaskIntoConstraints = NO;
    _stack.axis = UILayoutConstraintAxisVertical;
    _stack.spacing = 10;
    [_scroll addSubview:_stack];

    UILayoutGuide *safe = self.view.safeAreaLayoutGuide;
    UILayoutGuide *viewport = _scroll.frameLayoutGuide;
    UILayoutGuide *content = _scroll.contentLayoutGuide;
    NSLayoutConstraint *width = [_stack.widthAnchor constraintEqualToAnchor:viewport.widthAnchor
                                                                  constant:-2 * NHorizontalMargin];
    width.priority = UILayoutPriorityDefaultHigh;
    [NSLayoutConstraint activateConstraints:@[
        [_scroll.topAnchor constraintEqualToAnchor:safe.topAnchor],
        [_scroll.bottomAnchor constraintEqualToAnchor:safe.bottomAnchor],
        [_scroll.leadingAnchor constraintEqualToAnchor:safe.leadingAnchor],
        [_scroll.trailingAnchor constraintEqualToAnchor:safe.trailingAnchor],
        [content.widthAnchor constraintEqualToAnchor:viewport.widthAnchor],
        [_stack.centerXAnchor constraintEqualToAnchor:viewport.centerXAnchor],
        [_stack.widthAnchor constraintLessThanOrEqualToConstant:NMaximumContentWidth],
        width,
        [_stack.topAnchor constraintEqualToAnchor:content.topAnchor constant:28],
        [_stack.bottomAnchor constraintEqualToAnchor:content.bottomAnchor constant:-28],
    ]];
    [self displayScreen:n_desktop.initial];
}

- (void)updateTextLayoutWidth {
    CGRect safeBounds = UIEdgeInsetsInsetRect(self.view.bounds, self.view.safeAreaInsets);
    CGFloat width = MIN(NMaximumContentWidth, CGRectGetWidth(safeBounds) - 2 * NHorizontalMargin);
    if (width <= 0 || _heading.preferredMaxLayoutWidth == width) return;
    // A replaced stack item can initially measure with its unwrapped intrinsic width.
    _heading.preferredMaxLayoutWidth = width;
    for (UILabel *label in _texts) {
        label.preferredMaxLayoutWidth = width;
    }
}

- (void)viewWillLayoutSubviews {
    [super viewWillLayoutSubviews];
    [self updateTextLayoutWidth];
}

static UILabel *n_label(NSString *text, UIFontTextStyle style) {
    UILabel *label = [[UILabel alloc] initWithFrame:CGRectZero];
    label.text = text;
    label.font = [UIFont preferredFontForTextStyle:style];
    label.adjustsFontForContentSizeCategory = YES;
    label.numberOfLines = 0;
    label.lineBreakMode = NSLineBreakByCharWrapping;
    [label setContentCompressionResistancePriority:UILayoutPriorityRequired
                                           forAxis:UILayoutConstraintAxisVertical];
    return label;
}

- (void)displayScreen:(size_t)state {
    _state = state;
    const NDesktopScreen *screen = &n_desktop.screens[state];
    for (UIView *item in _stack.arrangedSubviews) {
        [_stack removeArrangedSubview:item];
        [item removeFromSuperview];
    }

    _heading = n_label(n_string(screen->heading), UIFontTextStyleTitle1);
    _heading.accessibilityIdentifier = @"screen-heading";
    _heading.accessibilityTraits |= UIAccessibilityTraitHeader;
    [_stack addArrangedSubview:_heading];

    NSMutableArray<UILabel *> *texts = [NSMutableArray arrayWithCapacity:screen->text_count];
    for (size_t i = 0; i < screen->text_count; ++i) {
        NSString *text = n_string(screen->texts[i]);
        if (text.length == 0) continue;
        UILabel *label = n_label(text, UIFontTextStyleBody);
        label.textColor = UIColor.secondaryLabelColor;
        label.accessibilityIdentifier = [NSString stringWithFormat:@"screen-text-%zu", i];
        [_stack addArrangedSubview:label];
        [texts addObject:label];
    }
    _texts = [texts copy];
    [self updateTextLayoutWidth];

    NSMutableArray<UIButton *> *buttons = [NSMutableArray arrayWithCapacity:screen->action_count];
    NSMutableDictionary<NSString *, UIButton *> *byID =
        [NSMutableDictionary dictionaryWithCapacity:screen->action_count];
    for (size_t i = 0; i < screen->action_count; ++i) {
        const NDesktopAction *action = &screen->actions[i];
        NSString *identifier = n_string(action->id);
        NSString *title = n_string(action->label);
        UIButtonConfiguration *configuration;
        if (action->is_link) {
            configuration = [UIButtonConfiguration plainButtonConfiguration];
            configuration.baseForegroundColor = UIColor.linkColor;
        } else {
            configuration = action->primary
                ? [UIButtonConfiguration filledButtonConfiguration]
                : [UIButtonConfiguration tintedButtonConfiguration];
        }
        configuration.title = title;
        configuration.titleLineBreakMode = NSLineBreakByCharWrapping;
        UIButton *button = [UIButton buttonWithConfiguration:configuration primaryAction:nil];
        button.accessibilityIdentifier = identifier;
        button.accessibilityLabel = title;
        if (action->is_link) {
            button.accessibilityTraits = (button.accessibilityTraits & ~UIAccessibilityTraitButton) |
                UIAccessibilityTraitLink;
        }
        [button addTarget:self action:@selector(choose:) forControlEvents:UIControlEventTouchUpInside];
        [_stack addArrangedSubview:button];
        [button.heightAnchor constraintGreaterThanOrEqualToConstant:44].active = YES;
        [buttons addObject:button];
        byID[identifier] = button;
    }
    if (buttons.count > 0) [_stack setCustomSpacing:20 afterView:_texts.lastObject ?: _heading];
    _buttons = [buttons copy];
    _buttonByID = [byID copy];
    [_scroll setContentOffset:CGPointZero animated:NO];
}

- (void)choose:(UIButton *)button {
    NSString *identifier = button.accessibilityIdentifier;
    if (!identifier || _buttonByID[identifier] != button) return;
    size_t destination = n_desktop_transition(&n_desktop, _state, identifier.UTF8String);
    if (destination != SIZE_MAX) [self displayScreen:destination];
}

- (BOOL)verifyCurrentScreen {
    [self.view layoutIfNeeded];
    const NDesktopScreen *screen = &n_desktop.screens[_state];
    NSArray<UIView *> *items = _stack.arrangedSubviews;
    if (![_heading.text isEqualToString:n_string(screen->heading)] ||
        (_heading.accessibilityTraits & UIAccessibilityTraitHeader) == 0 ||
        _buttons.count != screen->action_count ||
        items.count != 1 + _texts.count + screen->action_count || items.firstObject != _heading) return NO;

    NSUInteger textIndex = 0;
    for (size_t i = 0; i < screen->text_count; ++i) {
        NSString *text = n_string(screen->texts[i]);
        if (text.length == 0) continue;
        if (textIndex >= _texts.count) return NO;
        UILabel *label = _texts[textIndex];
        if (items[1 + textIndex] != label || ![label.text isEqualToString:text] ||
            ![label.accessibilityIdentifier isEqualToString:[NSString stringWithFormat:@"screen-text-%zu", i]] ||
            label.numberOfLines != 0 || label.lineBreakMode != NSLineBreakByCharWrapping) return NO;
        ++textIndex;
    }
    if (textIndex != _texts.count) return NO;

    for (size_t i = 0; i < screen->action_count; ++i) {
        const NDesktopAction *action = &screen->actions[i];
        UIButton *button = _buttons[i];
        NSString *identifier = n_string(action->id);
        NSArray<NSString *> *selectors = [button actionsForTarget:self forControlEvent:UIControlEventTouchUpInside];
        if (!button.enabled || _buttonByID[identifier] != button ||
            items[1 + _texts.count + i] != button ||
            ![button.accessibilityIdentifier isEqualToString:identifier] ||
            ![button.configuration.title isEqualToString:n_string(action->label)] ||
            (((button.accessibilityTraits & UIAccessibilityTraitLink) != 0) != action->is_link) ||
            ![selectors containsObject:NSStringFromSelector(@selector(choose:))] ||
            CGRectGetHeight(button.frame) < 43.5) return NO;
    }

    CGSize viewport = _scroll.bounds.size;
    CGSize content = _scroll.contentSize;
    CGRect scrollable = CGRectMake(0, 0, viewport.width, content.height);
    if (viewport.width <= 0 || viewport.height <= 0 ||
        fabs(content.width - viewport.width) > 0.5 ||
        !CGRectContainsRect(CGRectInset(scrollable, -0.5, -0.5), _stack.frame)) return NO;

    CGRect stackBounds = CGRectInset(_stack.bounds, -0.5, -0.5);
    CGFloat bottom = 0;
    for (UIView *view in items) {
        CGRect frame = view.frame;
        if (CGRectIsEmpty(frame) || !CGRectContainsRect(stackBounds, frame) ||
            CGRectGetMinY(frame) + 0.5 < bottom) return NO;
        if ([view isKindOfClass:UILabel.class] &&
            [(UILabel *)view sizeThatFits:CGSizeMake(CGRectGetWidth(frame), CGFLOAT_MAX)].height >
                CGRectGetHeight(frame) + 0.5) return NO;
        bottom = CGRectGetMaxY(frame);
    }
    return YES;
}

- (NSDictionary<NSString *, id> *)verifyActions:(NSArray<NSString *> *)actions {
    if (!self.view.window || ![self verifyCurrentScreen]) {
        return @{@"error": @"Initial screen did not lay out in the active UIKit window."};
    }
    NMobileController *probe = [[NMobileController alloc] init];
    const CGSize sizes[] = {CGSizeMake(320, 480), CGSizeMake(768, 700)};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); ++i) {
        probe.view.frame = (CGRect){CGPointZero, sizes[i]};
        for (size_t state = 0; state < n_desktop.screen_count; ++state) {
            [probe displayScreen:state];
            if (![probe verifyCurrentScreen]) {
                NSString *error = [NSString stringWithFormat:@"UIKit layout failed for screen %s at width %.0f.",
                    n_desktop.screens[state].id, sizes[i].width];
                return @{@"error": error};
            }
        }
    }

    NSMutableArray<NSString *> *screens =
        [NSMutableArray arrayWithObject:n_string(n_desktop.screens[_state].id)];
    for (NSString *identifier in actions) {
        UIButton *button = _buttonByID[identifier];
        size_t destination = n_desktop_transition(&n_desktop, _state, identifier.UTF8String);
        if (!button || destination == SIZE_MAX) {
            NSString *error = [NSString stringWithFormat:@"Action %@ is unavailable on screen %s.",
                identifier, n_desktop.screens[_state].id];
            return @{@"error": error};
        }
        [button sendActionsForControlEvents:UIControlEventTouchUpInside];
        if (_state != destination || ![self verifyCurrentScreen]) {
            return @{@"error": [NSString stringWithFormat:@"UIKit verification failed after action %@.", identifier]};
        }
        UILabel *currentHeading = _heading;
        [button sendActionsForControlEvents:UIControlEventTouchUpInside];
        if (_heading != currentHeading) {
            return @{@"error": [NSString stringWithFormat:@"UIKit accepted a stale control for %@.", identifier]};
        }
        [screens addObject:n_string(n_desktop.screens[_state].id)];
    }
    return @{@"screens": screens, @"final": screens.lastObject};
}

@end

static NSArray<NSString *> *verification_actions(void) {
    NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
    if (arguments.count < 2 || ![arguments[1] isEqualToString:@"--verify-ui"]) return nil;
    return [arguments subarrayWithRange:NSMakeRange(2, arguments.count - 2)];
}

static NSURL *report_url(void) {
    NSURL *documents = [NSFileManager.defaultManager URLsForDirectory:NSDocumentDirectory
                                                            inDomains:NSUserDomainMask].firstObject;
    return [documents URLByAppendingPathComponent:@"n-ui-report.json"];
}

@interface NSceneDelegate : UIResponder <UIWindowSceneDelegate>
@property (nonatomic, strong) UIWindow *window;
@end

@implementation NSceneDelegate {
    BOOL _verified;
}

- (void)scene:(UIScene *)scene
    willConnectToSession:(UISceneSession *)session
                 options:(UISceneConnectionOptions *)connectionOptions {
    (void)session;
    (void)connectionOptions;
    if (![scene isKindOfClass:UIWindowScene.class]) return;
    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    self.window.rootViewController = [[NMobileController alloc] init];
    [self.window makeKeyAndVisible];
}

- (void)sceneDidBecomeActive:(UIScene *)scene {
    (void)scene;
    NSArray<NSString *> *actions = verification_actions();
    if (!actions || _verified) return;
    _verified = YES;
    dispatch_async(dispatch_get_main_queue(), ^{
        NMobileController *controller = (NMobileController *)self.window.rootViewController;
        NSDictionary<NSString *, id> *result = [controller verifyActions:actions];
        NSError *error = nil;
        NSData *json = [NSJSONSerialization dataWithJSONObject:result options:0 error:&error];
        if (!json || ![json writeToURL:report_url() options:NSDataWritingAtomic error:&error]) {
            NSLog(@"Could not write UIKit verification report: %@", error);
        }
    });
}

@end

@interface NMobileAppDelegate : UIResponder <UIApplicationDelegate>
@end

@implementation NMobileAppDelegate

- (BOOL)application:(UIApplication *)application didFinishLaunchingWithOptions:(NSDictionary *)launchOptions {
    (void)application;
    (void)launchOptions;
    if (verification_actions()) [NSFileManager.defaultManager removeItemAtURL:report_url() error:nil];
    return YES;
}

- (UISceneConfiguration *)application:(UIApplication *)application
    configurationForConnectingSceneSession:(UISceneSession *)session
                                   options:(UISceneConnectionOptions *)options {
    (void)application;
    (void)options;
    UISceneConfiguration *configuration = [[UISceneConfiguration alloc] initWithName:@"N Window"
                                                                         sessionRole:session.role];
    configuration.delegateClass = NSceneDelegate.class;
    return configuration;
}

@end

int main(int argc, char **argv) {
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil, NSStringFromClass(NMobileAppDelegate.class));
    }
}
